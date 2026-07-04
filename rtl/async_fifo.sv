//=============================================================================
// async_fifo.sv — Parameterizable asynchronous FIFO (Cummings-style)
//
// Architecture (two independent clock domains):
//
//   wr_clk domain                          rd_clk domain
//   -------------                          -------------
//   wbin  (binary write ptr)               rbin  (binary read ptr)
//   wgray (Gray-coded write ptr) --------> rq1_wptr -> rq2_wptr (2-flop sync)
//   wq2_rptr <- wq1_rptr <---------------- rgray (Gray-coded read ptr)
//   full  = f(wgray_next, wq2_rptr)        empty = f(rgray_next, rq2_wptr)
//
// Pointers are (ADDR_W+1) bits wide: the extra MSB distinguishes "full"
// from "empty" when the low ADDR_W bits (the memory address) are equal.
//
// Only the Gray-coded pointers cross clock domains. Because a Gray code
// changes exactly one bit per increment, a destination-domain flop that
// samples the pointer mid-transition can only resolve to the old or the
// new value — both of which are valid, conservative pointer values. A
// binary pointer crossing could be sampled as an arbitrary mix of old and
// new bits (e.g. 0111 -> 1000 sampled as 1111), which is why binary
// pointers must never cross domains directly.
//=============================================================================

module async_fifo #(
    parameter WIDTH = 8,
    parameter DEPTH = 16              // must be a power of 2
) (
    // Write-domain interface
    input  logic             wr_clk,
    input  logic             wr_en,
    input  logic [WIDTH-1:0] wr_data,
    output logic             full,

    // Read-domain interface
    input  logic             rd_clk,
    input  logic             rd_en,
    output logic [WIDTH-1:0] rd_data,
    output logic             empty,

    // Global asynchronous active-low reset
    input  logic             arst_n
);

    localparam AW = $clog2(DEPTH);

    //-------------------------------------------------------------------------
    // Reset synchronizers — one per clock domain.
    //
    // The async reset asserts both domains immediately, but its DEASSERTION
    // is resynchronized separately into each domain (async-assert /
    // sync-deassert). Sharing a single reset-release flop across both
    // domains would itself be a CDC bug: the release edge would meet
    // setup/hold in at most one of the two clock domains.
    //-------------------------------------------------------------------------
    logic [1:0] wrst_sync, rrst_sync;
    wire        wrst_n = wrst_sync[1];   // write-domain synchronized reset
    wire        rrst_n = rrst_sync[1];   // read-domain synchronized reset

    always_ff @(posedge wr_clk or negedge arst_n)
        if (!arst_n) wrst_sync <= 2'b00;
        else         wrst_sync <= {wrst_sync[0], 1'b1};

    always_ff @(posedge rd_clk or negedge arst_n)
        if (!arst_n) rrst_sync <= 2'b00;
        else         rrst_sync <= {rrst_sync[0], 1'b1};

    //-------------------------------------------------------------------------
    // Write-domain pointer logic
    //-------------------------------------------------------------------------
    logic [AW:0] wbin, wgray;            // binary and Gray write pointers
    logic [AW:0] wq1_rptr, wq2_rptr;     // read pointer synchronized into
                                         // the write domain (2-flop)

    // Advance the binary pointer on an ACCEPTED write only (wr_en && !full).
    wire [AW:0] wbin_next  = wbin + {{AW{1'b0}}, (wr_en && !full)};
    // Binary-to-Gray: G = B ^ (B >> 1). Consecutive Gray values differ in
    // exactly one bit — the invariant the whole CDC scheme depends on.
    wire [AW:0] wgray_next = (wbin_next >> 1) ^ wbin_next;

    always_ff @(posedge wr_clk or negedge wrst_n)
        if (!wrst_n) {wbin, wgray} <= '0;
        else         {wbin, wgray} <= {wbin_next, wgray_next};

    // 2-flop synchronizer: read-domain Gray pointer into write domain
    always_ff @(posedge wr_clk or negedge wrst_n)
        if (!wrst_n) {wq2_rptr, wq1_rptr} <= '0;
        else         {wq2_rptr, wq1_rptr} <= {wq1_rptr, rgray};

    //-------------------------------------------------------------------------
    // Full flag.
    //
    // The FIFO is full when the write pointer has wrapped exactly once more
    // than the (synchronized) read pointer, i.e. the pointers address the
    // same memory word but differ in wrap parity. In Gray code that is:
    // the two MSBs are INVERTED and all lower bits are equal.
    //
    // The comparison must use wgray_next (the pointer value AFTER the write
    // being decided this cycle), so that full asserts in the same cycle the
    // last free slot is consumed. Comparing the current wgray instead opens
    // a one-cycle window where the FIFO is already full but the flag has
    // not yet asserted — the classic single-cycle full-flag race.
    //
    // wq2_rptr lags the true read pointer by the synchronizer latency, so
    // full can only be PESSIMISTIC (assert while space just freed up) —
    // never optimistic. That conservatism is the safety argument.
    //-------------------------------------------------------------------------
`ifdef BUG_STALE_FULL
    // BUG (Part 4, enabled only by the bug_* formal tasks): the comparison
    // uses the CURRENT wgray instead of wgray_next, i.e. a pointer value
    // that is stale by exactly one write. full therefore asserts one
    // wr_clk cycle late: after the write that consumes the last slot there
    // is a one-cycle window in which the FIFO is full but full == 0, and a
    // concurrent producer write in that window overflows the FIFO.
    wire full_next = (wgray == {~wq2_rptr[AW:AW-1], wq2_rptr[AW-2:0]});
`else
    wire full_next = (wgray_next == {~wq2_rptr[AW:AW-1], wq2_rptr[AW-2:0]});
`endif

    always_ff @(posedge wr_clk or negedge wrst_n)
        if (!wrst_n) full <= 1'b0;
        else         full <= full_next;

    //-------------------------------------------------------------------------
    // Read-domain pointer logic
    //-------------------------------------------------------------------------
    logic [AW:0] rbin, rgray;            // binary and Gray read pointers
    logic [AW:0] rq1_wptr, rq2_wptr;     // write pointer synchronized into
                                         // the read domain (2-flop)

    wire [AW:0] rbin_next  = rbin + {{AW{1'b0}}, (rd_en && !empty)};
    wire [AW:0] rgray_next = (rbin_next >> 1) ^ rbin_next;

    always_ff @(posedge rd_clk or negedge rrst_n)
        if (!rrst_n) {rbin, rgray} <= '0;
        else         {rbin, rgray} <= {rbin_next, rgray_next};

    // 2-flop synchronizer: write-domain Gray pointer into read domain
    always_ff @(posedge rd_clk or negedge rrst_n)
        if (!rrst_n) {rq2_wptr, rq1_wptr} <= '0;
        else         {rq2_wptr, rq1_wptr} <= {rq1_wptr, wgray};

    //-------------------------------------------------------------------------
    // Empty flag.
    //
    // Empty when the read pointer catches the (synchronized) write pointer:
    // full (AW+1)-bit Gray equality. rq2_wptr lags the true write pointer,
    // so empty is likewise pessimistic (may report empty while a word was
    // just written) — again conservative in the safe direction.
    //-------------------------------------------------------------------------
    wire empty_next = (rgray_next == rq2_wptr);

    always_ff @(posedge rd_clk or negedge rrst_n)
        if (!rrst_n) empty <= 1'b1;
        else         empty <= empty_next;

    //-------------------------------------------------------------------------
    // Dual-port memory — write port in wr_clk domain, asynchronous read
    // port addressed by the read-domain pointer (simple dual-port RAM).
    // Only the low AW pointer bits address the memory; the MSB is wrap
    // parity only.
    //-------------------------------------------------------------------------
    logic [WIDTH-1:0] mem [0:DEPTH-1];

    always_ff @(posedge wr_clk)
        if (wr_en && !full)
            mem[wbin[AW-1:0]] <= wr_data;

    assign rd_data = mem[rbin[AW-1:0]];

`ifdef FORMAL
    //-------------------------------------------------------------------------
    // Formal checker hookup. All properties live in formal/fifo_formal.sv;
    // this guarded instantiation is the open-source substitute for an SVA
    // `bind` (not implemented in Yosys' Verilog frontend). Invisible to
    // synthesis and simulation.
    //-------------------------------------------------------------------------
    fifo_formal #(.WIDTH(WIDTH), .DEPTH(DEPTH)) f_chk (
        .wr_clk  (wr_clk),   .rd_clk  (rd_clk),   .arst_n (arst_n),
        .wr_en   (wr_en),    .wr_data (wr_data),
        .rd_en   (rd_en),    .rd_data (rd_data),
        .full    (full),     .empty   (empty),
        .wrst_n  (wrst_n),   .rrst_n  (rrst_n),
        .wrst_sync(wrst_sync), .rrst_sync(rrst_sync),
        .wbin    (wbin),     .wgray   (wgray),
        .wq1_rptr(wq1_rptr), .wq2_rptr(wq2_rptr),
        .rbin    (rbin),     .rgray   (rgray),
        .rq1_wptr(rq1_wptr), .rq2_wptr(rq2_wptr)
    );
`endif

endmodule
