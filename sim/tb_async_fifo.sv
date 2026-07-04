//=============================================================================
// tb_async_fifo.sv — simulation sanity baseline (Icarus Verilog)
//
// NOT the verification signoff — just a smoke test that the RTL behaves
// before formal work starts. Drives two unrelated clocks (periods 7 ns and
// 11 ns), pushes random data with random write gaps, pops with random read
// gaps, and checks every popped word against a reference queue (order and
// value). Runs twice logically via parameter plusargs would be overkill;
// one asymmetric-clock run is enough for a smoke test.
//=============================================================================
`timescale 1ns/1ps

module tb_async_fifo;

    localparam WIDTH = 8;
    localparam DEPTH = 16;
    localparam N_ITEMS = 2000;

    logic wr_clk = 0, rd_clk = 0, arst_n = 0;
    logic wr_en = 0, rd_en = 0;
    logic [WIDTH-1:0] wr_data;
    logic [WIDTH-1:0] rd_data;
    logic full, empty;

    async_fifo #(.WIDTH(WIDTH), .DEPTH(DEPTH)) dut (.*);

    // Two unrelated (coprime-period) free-running clocks
    always #3.5 wr_clk = ~wr_clk;   // 7 ns period
    always #5.5 rd_clk = ~rd_clk;   // 11 ns period

    // Reference model: queue of all accepted writes
    logic [WIDTH-1:0] ref_q[$];
    logic [WIDTH-1:0] expect_data;
    integer n_written = 0, n_read = 0, n_errors = 0;

    // --- Write side ---------------------------------------------------------
    initial begin
        @(posedge arst_n);
        repeat (3) @(posedge wr_clk);
        while (n_written < N_ITEMS) begin
            @(posedge wr_clk);
            wr_en   <= ($urandom_range(0, 99) < 70);   // 70% write pressure
            wr_data <= $urandom;
        end
        wr_en <= 0;
    end

    // Record accepted writes at the clock edge (what the DUT actually took)
    always @(posedge wr_clk)
        if (arst_n && wr_en && !full) begin
            ref_q.push_back(wr_data);
            n_written = n_written + 1;
        end

    // --- Read side ----------------------------------------------------------
    initial begin
        @(posedge arst_n);
        repeat (3) @(posedge rd_clk);
        forever begin
            @(posedge rd_clk);
            rd_en <= ($urandom_range(0, 99) < 60);     // 60% read pressure
        end
    end

    // Check accepted reads against the reference queue
    always @(posedge rd_clk)
        if (arst_n && rd_en && !empty) begin
            if (ref_q.size() == 0) begin
                $display("ERROR t=%0t: DUT presented data but reference queue empty (underflow)", $time);
                n_errors = n_errors + 1;
            end else begin
                expect_data = ref_q.pop_front();
                if (rd_data !== expect_data) begin
                    $display("ERROR t=%0t: read %0d got 0x%02h expected 0x%02h",
                             $time, n_read, rd_data, expect_data);
                    n_errors = n_errors + 1;
                end
            end
            n_read = n_read + 1;
        end

    // Flag sanity: full and empty never simultaneous once both domains are
    // out of reset
    always @* if (arst_n && full && empty && $time > 100) begin
        $display("ERROR t=%0t: full && empty simultaneously", $time);
        n_errors = n_errors + 1;
    end

    // --- Control ------------------------------------------------------------
    initial begin
        arst_n = 0;
        #40 arst_n = 1;

        // Wait until all written items have been read back
        wait (n_written == N_ITEMS);
        wait (n_read >= N_ITEMS);
        repeat (10) @(posedge rd_clk);

        $display("---------------------------------------------");
        $display("written=%0d read=%0d errors=%0d", n_written, n_read, n_errors);
        if (n_errors == 0 && n_read == N_ITEMS)
            $display("TB PASS");
        else
            $display("TB FAIL");
        $finish;
    end

    initial begin
        #2_000_000;
        $display("TB TIMEOUT (deadlock?) written=%0d read=%0d", n_written, n_read);
        $finish;
    end

endmodule
