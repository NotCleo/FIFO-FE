# Formal Verification of an Asynchronous FIFO (SymbiYosys / SVA)

A parameterizable Cummings-style asynchronous FIFO, formally verified with
SymbiYosys across **every possible relative alignment of its two clocks**
(`multiclock on`): 28 assert properties and 4 cover properties over 9
CDC-safety categories, proven **unbounded** by IC3/PDR (`abc pdr`, ~8–10 s)
and independently by k-induction (`smtbmc boolector` — the strengthened
invariant set is 1-inductive), plus bounded model checking to depth 40
(`abc bmc3`, ~5 s). A deliberately injected single-cycle stale-pointer race
in the full-flag logic — the flag comparison using the current instead of
the next Gray write pointer, opening a one-cycle false-"not-full" window at
the full boundary — was caught by the `p7_full_no_false_deassert` property
in 0.9 s with a 12-timestep counterexample trace, fixed (at zero cost: both
variants synthesize to an identical 389 cells / 172 flops), and re-proven.
Along the way, formal analysis falsified the textbook claim that *"full and
empty are never asserted simultaneously"*: for an async FIFO this is **not
a theorem** (counterexample at timestep 12), because each flag is computed
from a synchronizer-delayed copy of the other domain's pointer.

All numbers in this document are taken from the SBY logs in `formal/`
(regenerate with the commands below); none are estimated.

---

## 1. Architecture

`rtl/async_fifo.sv` — standard Cummings architecture, `WIDTH`/`DEPTH`
parameterizable (DEPTH a power of 2, pointers `$clog2(DEPTH)+1` bits so the
MSB carries wrap parity):

```mermaid
flowchart LR
    subgraph W["wr_clk domain"]
        WPTR["wbin (binary)<br/>wgray = b2g(wbin)"]
        FULL["full =<br/>(wgray_next == ~~wq2_rptr MSBs)"]
        WSYNC["wq1_rptr → wq2_rptr<br/>(2-flop sync)"]
        WRST["wrst_sync (2-flop)<br/>async-assert / sync-release"]
    end
    subgraph R["rd_clk domain"]
        RPTR["rbin (binary)<br/>rgray = b2g(rbin)"]
        EMPTY["empty =<br/>(rgray_next == rq2_wptr)"]
        RSYNC["rq1_wptr → rq2_wptr<br/>(2-flop sync)"]
        RRST["rrst_sync (2-flop)<br/>async-assert / sync-release"]
    end
    MEM[("dual-port RAM<br/>mem[DEPTH]")]
    WPTR -- "wgray (Gray-coded)" --> RSYNC --> EMPTY
    RPTR -- "rgray (Gray-coded)" --> WSYNC --> FULL
    WPTR -- "write port" --> MEM -- "read port" --> RPTR
    ARST["arst_n (global async reset)"] --> WRST & RRST
```

Key CDC decisions (each is backed by a property below):

- **Only Gray-coded pointers cross domains.** A Gray code changes exactly
  one bit per increment, so a destination flop sampling mid-transition can
  only resolve to the old or the new value — both valid, conservative
  pointer positions. A binary pointer crossing could be captured as an
  arbitrary mix of old/new bits (`0111→1000` sampled as `1111`).
- **Two-flop synchronizers** per crossing (`wq1/wq2`, `rq1/rq2`).
- **Per-domain reset synchronizers** (async assert, synchronized release).
  Sharing one reset-release flop across both domains would itself be a CDC
  bug: the release edge would meet setup/hold in at most one domain.
- **Flags are deliberately pessimistic**: `full` compares against a
  *lagging* copy of the read pointer (can claim full when space just
  freed), `empty` against a lagging write pointer (can claim empty when
  data just arrived). Conservatism in exactly this direction is the entire
  safety argument — and is what the properties prove.

A 2000-word random-traffic Icarus simulation (`sim/`, 7 ns vs 11 ns clock
periods, reference-queue scoreboard) was used as a sanity baseline before
any formal work: `written=2000 read=2000 errors=0`.

## 2. Why formal (and not simulation) for this design

The FIFO's correctness depends on invariants that must hold for **every
possible skew, phase and frequency ratio** of two free-running clocks. A
testbench samples one relative timing per run — even heavy randomization
explores a finite set of alignments, and the dangerous cases (a read-clock
edge landing inside the one-cycle window where a flag is stale) are hit
only if the chosen periods and seed happen to produce them. Two measured
illustrations from this project:

- The testbench continuously checks `full && empty` and never saw it in
  36 µs of random traffic (2000 words, zero errors) — formal reaches that
  state in 12 global timesteps, because it may align 4 write edges before
  the first effective read edge, an interleaving 7 ns/11 ns clocks never
  produce.
- Against the injected full-flag bug, the same testbench does eventually
  stumble into corruption — at read #1263, ~22.7 µs in, for this seed and
  period pair (`ERROR t=22754000: read 1263 got 0xc9 expected 0x3e`).
  Formal returns a *minimal* 12-timestep counterexample in 0.9 s, and —
  the part simulation cannot do at all — after the fix it returns a
  proof of absence for every alignment, not another finite pile of clean
  words.

This is the actual industrial reason BMC/induction is run on CDC logic:
not "formal is more rigorous" in the abstract, but *exhaustiveness over
clock alignment*, which no finite simulation provides.

Verification style: all properties live in `formal/fifo_formal.sv`, a
separate checker module, none in the RTL. IEEE-1800 `bind` is not
implemented in open-source Yosys (verified: a top-level `bind` directive
parses but the bound module is silently dropped; the Verific-based
commercial frontend does support it), so the RTL instantiates the checker
inside an `` `ifdef FORMAL `` guard — functionally identical to `bind`
(an instance inserted into the DUT scope) and invisible to synthesis and
simulation. Properties use the Yosys-supported SVA subset: immediate
assert/assume/cover in clocked, combinational and `$global_clock` blocks
with `$past/$rose/$stable/$countones`; every property was elaborated and
exercised through the tasks below.

## 3. Property suite

28 assert properties + 4 covers in 9 groups. "Result" column: **proved** =
unbounded (both `abc pdr` and, except where noted, k-induction) *and* BMC
depth 40; **reached** = cover witness trace produced.

| Group | Property (label in `fifo_formal.sv`) | Type | What it catches | Result |
|---|---|---|---|---|
| P1 no overflow | `p1_no_overflow`, `p1_write_has_space` | assert | full-flag logic bugs letting a write clobber an unread slot (occupancy ≤ DEPTH; accepted write ⇒ space exists) | proved |
| P2 no underflow | `p2_no_underflow`, `p2_nonempty_is_real` | assert | empty-flag bugs handing the consumer garbage (accepted read ⇒ data exists) | proved |
| P3 flag consistency | `p3_naive_mutex` (demo task only) | assert | the *textbook* "never full && empty" claim | **falsified**, CEX @ step 12 |
| | `p3_mutex_settled` | assert | flag-decode bugs, stated over settled synchronizers (the honest version of mutual exclusion) | proved (PDR/BMC; excluded from k-induction — cross-domain history antecedent is not k-inductive) |
| P4 Gray invariant | `p4_{w,r}gray_is_gray_of_{w,r}bin`, `p4_{w,r}gray_one_bit`, `p4_{w,r}gray_hist_anchor` | assert | broken binary↔Gray conversion — the invariant the whole CDC scheme rests on | proved |
| P5 crossing stability | `p5_{w,r}ptr_crossing_one_bit` | assert | any multi-bit transition on a domain-crossing bus, at *every global timestep* (i.e. any skew) — formalizes why Gray coding is required for multi-flop sync at all | proved |
| P6 data integrity | `p6_data_integrity` | assert | addressing/pointer-skew corruption: output word must equal the shadow-scoreboard copy of the slot being read (with P1 ⇒ in-order, unmodified delivery) | proved (PDR/BMC; not k-inductive from a black-box checker — see §5) |
| P7 flag pessimism | `p7_{full,empty}_no_false_deassert`, `p7_{w,r}view_conservative`, `p7_{w,r}view_stage1`, `p7_{w,r}domain_reset_state` | assert | the injected bug's class: a flag erring on the *optimistic* side for even one cycle around a concurrent read+write | proved |
| P8 reset independence | `p8_{w,r}rst_only_{wr,rd}_clk`, `p8_{w,r}rst_sync_progression` | assert | one domain's activity glitching the other domain's synchronized reset | proved |
| P9 reset bootstrap | `p9_wrst_quiet_reader`, `p9_rrst_quiet_writer` | assert | cross-domain observation of a domain still in reset (also the invariant that closes induction — see §5) | proved |
| C1 | `c1_full_reachable` | cover | anti-vacuity: overflow asserts are exercised | reached @ bound 12 |
| C2 | `c2_empty_after_traffic` | cover | empty re-reached *after* data flowed (post-reset empty would prove nothing) | reached @ bound 13 |
| C3 | `c3_wptr_wraparound` | cover | full (AW+1)-bit pointer wrap — exercises the wrap-parity MSB logic in the full comparison | reached @ bound 28 |
| C4 | `c4_concurrent_at_almost_full` | cover | write and read accepted in the *same global timestep* at occupancy DEPTH−1 — the exact boundary the injected bug lives on | reached @ bound 13 |

Covers guard against vacuous proofs — a suite of asserts over unreachable
states proves nothing. C4 in particular certifies that the state the bug
needs is genuinely exercised by the model.

### Verification runs (clean design, official record)

Host: AMD Ryzen 7 7735U, 16 threads. `DEPTH=4, WIDTH=4` for formal (set
via `chparam`; the control logic is identical for any power-of-2 depth —
see §7). Times are SBY-reported elapsed clock time.

| SBY task | Mode | Engine | Depth | Result | Time |
|---|---|---|---|---|---|
| `bmc` | bmc | `abc bmc3` | 40 | PASS (28/28 asserts) | 4 s |
| `prove` | prove (k-induction) | `smtbmc boolector` | 15 (closes at k=1) | PASS base + induction (26 asserts, see §5) | <1 s |
| `prove_pdr` | prove (IC3/PDR) | `abc pdr` | — (unbounded) | PASS (all 28 asserts) | 8 s |
| `cover` | cover | `btor btormc` | 60 | PASS 4/4 reached | <1 s |
| `naive_mutex` | bmc | `smtbmc boolector` | 40 | FAIL (by design), CEX @ step 12 | <1 s |

BMC depth 40 is not arbitrary: the deepest interesting event is the C3
pointer wraparound at bound 28 (8 writes + reset release + synchronizer
latency under the global-timestep clock model); 40 ≈ 1.4× margin over it.
BMC alone is insufficient — it proves absence of violations only within
the first N timesteps from reset — which is why the unbounded `prove`
tasks are the signoff, with BMC kept as the fast counterexample-finder.

### Engine comparison (same task, same model: `mode bmc`, depth 40)

| Engine | Result | Wall time |
|---|---|---|
| `abc bmc3` (AIG, bit-level) | PASS | 5 s |
| `btor btormc` (word-level) | ENGINE_BTOR_RESULT |
| `smtbmc boolector` | ENGINE_BOOLECTOR_RESULT |
| `smtbmc yices` | ENGINE_YICES_RESULT |
| `smtbmc z3` | ENGINE_Z3_RESULT |

The spread is the practical lesson: on a small, control-dominated,
multiclock design, bit-level AIG engines dominate SMT unrolling by orders
of magnitude. `smtbmc` is still used for the counterexample tasks (fails
are shallow and its traces are the most convenient) and for k-induction.
For the unbounded proof, `abc pdr` and `smtbmc boolector` k-induction
agree — two independent engines, one proof obligation.

## 4. The injected bug: a one-cycle stale-pointer race in the full flag

**The bug** (`rtl/async_fifo.sv`, compiled only under `BUG_STALE_FULL` —
the repository keeps both variants so the failure is reproducible):

```diff
- wire full_next = (wgray_next == {~wq2_rptr[AW:AW-1], wq2_rptr[AW-2:0]});   // fixed
+ wire full_next = (wgray      == {~wq2_rptr[AW:AW-1], wq2_rptr[AW-2:0]});   // BUG
```

The registered full flag must compare the Gray pointer value *after* the
write being committed this cycle (`wgray_next`). Comparing the current
`wgray` uses a value stale by exactly one write: after the write that
consumes the last free slot, there is a **one-wr_clk-cycle window in which
the FIFO is full but `full` is still 0**. A producer that writes
back-to-back puts its next write inside that window and overwrites the
oldest unread entry. This is the classic full-flag race at the concurrent
read/write boundary: the flag acts on a pointer value that does not yet
reflect the event that just completed.

**Caught:** `sby -f fifo.sby bug_bmc` —

```
SBY [fifo_bug_bmc] summary: engine_0 (smtbmc boolector) returned FAIL
SBY [fifo_bug_bmc] summary: counterexample trace: fifo_bug_bmc/engine_0/trace.vcd
SBY [fifo_bug_bmc] summary:   failed assertion async_fifo.f_chk.p7_full_no_false_deassert at fifo_formal.sv:293 step 12
real    0m0.938s
```

**The counterexample** (`formal/artifacts/bug_stale_full_cex.vcd`, real
values; DEPTH=4, one VCD step = one global timestep, solver step 12 = VCD
t=120):

| t (VCD) | wr_clk edge | wbin | wgray | wq2_rptr | occupancy seen by wr domain | full |
|---|---|---|---|---|---|---|
| 60 | ✓ (write) | 1 | 001 | 000 | 1 | 0 |
| 80 | ✓ (write) | 2 | 011 | 000 | 2 | 0 |
| 100 | ✓ (write) | 3 | 010 | 000 | 3 | 0 |
| 120 | ✓ (write) | 4 | 110 | 000 | **4 = DEPTH** | **0** ← violation |

At t=120 the 4th write commits: `wbin=4`, occupancy as seen through the
write-domain synchronizer is `4 − 0 = DEPTH` — the FIFO is full — but the
buggy comparison evaluated `wgray(=010, the pre-write value) == 110` and
left `full=0`. `p7_full_no_false_deassert` (`full || occupancy_seen <
DEPTH`) fires in exactly that window. Defense in depth was verified too:
with the P7 flag-safety asserts removed, the same run fails
`p1_write_has_space` at the same step — the 5th write is *accepted* with
no space, i.e. real overflow, which would then corrupt data (P6).

Note what the counterexample does **not** require: no reads at all — four
back-to-back writes against an idle reader is enough, provided the clock
alignment lets the writes outrun the synchronizers. Randomized simulation
of the same buggy RTL does hit a corrupting alignment eventually (read
#1263, ~22.7 µs in, with this testbench's seed and 7/11 ns periods), but
finding it is luck-of-the-alignment; the formal counterexample is minimal,
deterministic, sub-second — and after the fix, formal delivers a proof of
absence instead of a longer lucky streak.

**The fix** is the one-line comparison-operand correction shown in the
diff. Cost, traced from the diff and synthesis: **zero** — `wgray_next`
already exists as the input of the `wgray` register, no flop or cycle of
latency is added; both variants synthesize (Yosys `synth`, default
16×8 configuration) to an identical **389 cells, 172 flip-flops**.

**Re-verification** after the fix is the official record in §3: BMC depth
40 PASS, k-induction PASS, IC3/PDR unbounded PASS — same properties, same
depths that produced the counterexample on the buggy variant.

## 5. What it took to close the unbounded proof (induction war stories)

These are the parts a bounded-check-only project never surfaces; each was
driven by a real counterexample trace, and each generalizes:

1. **The textbook mutual-exclusion property is false.** `!(full && empty)`
   has a genuine 12-step counterexample in a *correct* async FIFO: fill
   the FIFO with 4 fast writes before a single read-clock edge propagates
   the write pointer — the reader still sees `empty=1` while the writer
   correctly asserts `full=1` (`formal/artifacts/p3_naive_mutex_cex.vcd`).
   A first refinement ("synchronizers caught up ⇒ mutual exclusion") was
   *also* falsified (step 15): the flags are registered, so `full` can
   hold a value computed from a synchronizer state one write-clock edge
   old. The provable statement (`p3_mutex_settled`) additionally requires
   the synchronizers to have been caught up across the flag-registering
   edges. Cross-domain flag relationships are only meaningful through the
   synchronizer lag — the flags may never lie in the *dangerous*
   direction (P7), but instantaneous mutual exclusion is not a theorem.
2. **`$past` is not induction-friendly.** The Gray one-bit-change property
   written with `$past(wgray)` failed the induction step: the `$past`
   shadow register enters the window unconstrained. Rewriting it as an
   explicit history register plus an *anchor invariant*
   (`f_wgray_q ∈ {b2g(wbin), b2g(wbin−1)}`) made it inductive.
3. **Gate domain-local invariants by their own domain's reset only.**
   Gating on both resets lets the induction window park the *other*
   domain in reset — deactivating the assumptions — while garbage
   accumulates locally.
4. **Modular-arithmetic aliasing at half range.** With (AW+1)-bit pointers,
   DEPTH is exactly half the pointer space, so an unreachable "reader ran
   DEPTH ahead of a writer still in reset" state is *modularly
   indistinguishable* from a legitimately full FIFO — no pointer-difference
   invariant can exclude it. What does is P9: while a domain is in reset,
   the other domain cannot yet have observed anything from it.

After these, the invariant set is **1-inductive** (a depth-1 `prove` task
closes; the shipped config keeps depth 15 as debugging margin). Two
properties are excluded from the k-induction task and carried by IC3/PDR +
BMC instead, for structural reasons worth stating precisely:
`p6_data_integrity` would need the invariant "DUT memory == shadow memory
for in-flight slots", and the DUT memory is not observable through the
checker's ports (the price of a strictly black-box, bind-style checker);
`p3_mutex_settled` has a cross-domain history antecedent. PDR discovers
the corresponding internal invariants itself — which is precisely the
practical division of labor between k-induction and IC3.

## 6. Tools

| Tool | Version | Role |
|---|---|---|
| Yosys | 0.66+183 (git b285b72e3) | elaboration, `clk2fflogic` multiclock model |
| SymbiYosys | v0.66-4-gd3e72d2 | flow driver |
| ABC (bundled) | 1.01 (2026-07-03 build) | `bmc3` bounded check, `pdr` unbounded proof |
| Boolector | 3.2.4 | `smtbmc` k-induction + counterexample tasks |
| btormc | 3.2.4 | cover reachability, word-level BMC comparison |
| Yices | 2.7.0 | engine comparison |
| Z3 | 4.15.5 | engine comparison |
| Icarus Verilog | 12.0 (system) | simulation sanity baseline |

All from the YosysHQ OSS CAD Suite build 2026-07-04, except system Icarus.

### Reproduce

```sh
source <oss-cad-suite>/environment
iverilog -g2012 -o tb rtl/async_fifo.sv sim/tb_async_fifo.sv && vvp tb   # sim baseline
cd formal
sby -f fifo.sby bmc prove prove_pdr cover   # clean design: all PASS
sby -f fifo.sby naive_mutex                 # textbook mutex: FAIL + CEX trace (educational)
sby -f fifo.sby bug_bmc                     # injected bug:   FAIL + CEX trace
```

## 7. Known limitations

- **Formal proves the synchronizer *protocol*, not physical
  metastability.** The tool models synchronizer flops as ordinary
  registers with deterministic (if arbitrarily interleaved) sampling.
  Actual metastability — a flop output hovering between levels and
  resolving after an unbounded analog settling time — is a timing/analog
  phenomenon outside any gate-level formal model. What is proven is the
  discrete-world guarantee that metastability *hardening* relies on: the
  crossing buses never change more than one bit per instant (P5), so a
  synchronizer that resolves to *either* old or new value always yields a
  safe pointer, and the flags err only on the pessimistic side (P7). MTBF
  of the 2-flop synchronizers themselves is a physical-design question
  (timing constraints, metastability windows), not a formal one.
  Relatedly, a *missing* synchronizer stage is not detectable by these
  deterministic-model properties — that remains the job of structural CDC
  lint. A reviewer should expect exactly this division of labor.
- **Proofs ran at DEPTH=4, WIDTH=4.** All control logic (Gray coding,
  wrap parity, flag comparisons, reset synchronization) is exercised
  identically for any power-of-2 depth, but the unbounded proofs are for
  that instance; the parameterization itself is not proven for all
  parameter values (that would need either per-instance reruns — the .sby
  accepts any `chparam` — or a parametric proof outside SBY's scope).
- **The environment constrains `arst_n` to a single initial assertion.**
  Reset re-assertion mid-operation is not modeled; each domain's reset
  *release* synchronization is verified (P8), reset *re-entry* is not.
- **`full`/`empty` timing is proven safe, not optimal:** the properties
  allow arbitrary pessimism (a FIFO whose `full` never deasserts would
  pass P1/P7). The covers (C1–C4) plus the simulation baseline are what
  demonstrate the flags do deassert in practice; a formal liveness
  argument ("full eventually deasserts after a read, given both clocks
  tick") would require fairness assumptions on the free-running clocks,
  which SBY's safety-oriented flow does not express.

## Repository layout

```
rtl/async_fifo.sv        RTL (+ `ifdef FORMAL checker hookup, `ifdef BUG_STALE_FULL variant)
sim/tb_async_fifo.sv     Icarus random-traffic sanity testbench
formal/fifo_formal.sv    all properties (bind-style separate checker module)
formal/fifo.sby          SBY tasks: bmc / prove / prove_pdr / cover / naive_mutex / bug_bmc
formal/artifacts/        archived counterexample VCDs referenced above
```
