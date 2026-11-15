# HYP-B1 / Finding B-4 Behavioral Quotient Refinement Benchmark

- **Artifact**: `wave6-report.json` contains the full Wave 6 rerun, including fresh measurements for earlier waves. The original `report.json` preserves the earlier run unchanged. The operation ratios count readout evaluations, transition evaluations and pair checks; they exclude other housekeeping work.
- **Harness**: `code/rust/checks/checks_g07/src/bin/bench_behavioral_quotient.rs`
- **Integration Test**: `code/rust/checks/checks_g07/tests/test_bench_behavioral_quotient.rs`
- **Command**:
  ```pwsh
  cargo run --offline --release --manifest-path code/rust/Cargo.toml -p checks_g07 --features grp_c --bin bench_behavioral_quotient -- --json
  ```

## Task, Comparison Class, and Cost Measure (`hopcroft_comparison`)

- **Task**: Compute exact canonical behavioral quotient equivalence partitions (`canonicalize_partition` first-appearance class IDs matching `Moore::behavioral_partition()`) across `N in {16, 32, 64, 128, 256, 512, 1024}` states with `|C| = 8` contexts on two contrasting families:
  - **Family A (`aliased_bursty_k16`)**: bounded `K = 16` equivalence classes (`K <= N`, $O(\log K)$ separating diameter).
  - **Family B (`deep_chain_splitter`)**: $\Theta(N)$-depth delay-chain Moore machine (`L = N/2` equivalence rungs of size 2; shortest separating word for top rungs has length `N/2 - 1`).
- **Comparison Class**:
  - `RadixWorkspace` (`RefinementWorkspace`): pre-allocated stable radix signature passes over all `N` states and `|C|` contexts until stabilization (`O(|C| * N)` per pass, `O(depth * |C| * N)` total).
  - `HopcroftWorkspace`: pre-allocated in-place inverse transition CSR + `elems`/`pos`/`block_first`/`block_len`/`class_of` partition refinement + `(block, context)` worklist with smaller-half pushing (`O(|C| * N log N)` worst-case, `O(|C| * N)` on chain splitters).
- **Cost Measure**: Deterministic sum of counted `readout_evals + transition_evals + pair_checks` (`radix_ops`, `hopcroft_ops`), basis-point ratio `ratio_bps = 10_000 * hopcroft_ops / radix_ops`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`alloc_calls = 0`).

## Measured Wave-2 Results (`wave6-report.json`)

- **Family A (`aliased_bursty_k16`, `|C| = 8`, `K = 16`)**:
  - `N = 16`: `radix_ops = 1,021`, `hopcroft_ops = 655` (`ratio_bps = 6415`, `allocs = (0, 0)`)
  - `N = 128`: `radix_ops = 16,172`, `hopcroft_ops = 5,551` (`ratio_bps = 3432`, `allocs = (0, 0)`)
  - `N = 512`: `radix_ops = 67,628`, `hopcroft_ops = 21,511` (`ratio_bps = 3180`, `allocs = (0, 0)`)
  - `N = 1024`: `radix_ops = 136,236`, `hopcroft_ops = 42,791` (`ratio_bps = 3140`, `allocs = (0, 0)`)
  - Both algorithms scale linearly on shallow bounded `K = 16` (`hopcroft_ops ~ 31.4%` of `radix_ops` at `N = 1024`), so Family A exhibits no asymptotic crossover beyond a bounded constant factor.
- **Family B (`deep_chain_splitter`, `|C| = 8`, `K = N/2`, depth `N/2 - 1`)**:
  - `N = 16` (`K = 8`): `radix_ops = 2,754`, `hopcroft_ops = 669` (`ratio_bps = 2429`)
  - `N = 32` (`K = 16`): `radix_ops = 12,354`, `hopcroft_ops = 1,485` (`ratio_bps = 1202`, passes `< 20%` gate)
  - `N = 128` (`K = 64`): `radix_ops = 215,106`, `hopcroft_ops = 6,381` (`ratio_bps = 296`)
  - `N = 512` (`K = 256`): `radix_ops = 3,514,434`, `hopcroft_ops = 25,965` (`ratio_bps = 73`, `hopcroft_ops * 5 < radix_ops` by ~27x margin)
  - `N = 1024` (`K = 512`): `radix_ops = 14,106,690`, `hopcroft_ops = 52,077` (`ratio_bps = 36`, `0.36%` of `radix_ops`, `hopcroft_ops * 5 < radix_ops` by ~54x margin)

## Summary Metrics (Wave-1 `C = 3` + Wave-2 `|C| = 8` + Wave-3 Dynamic + Wave-4 Batched + Wave-5 CFG Growth + Wave-6 CFG Lifecycle Compaction)

- **Controls**: `13 / 13` passed (`all_controls_passed = true`), including:
  - `falsification:dynamic_global_cone_saturation` (`tier=ReducedSuperNodeHopcroft`, `cone_len=64` on `n=64`, `dyn_ops=2,288 >= hop_ops=1,322`, `allocs=0+0`, `oracle_ok=true`)
  - `repair:adaptive_tier2_direct_hopcroft_switch` (`full(cone=64 k=64/64 adapt_ops=1,776 non_ops=2,288 alloc=0)`, `partial(cone=24 tier=DirectFullHopcroft pk=44/44 ext_tier=AcyclicConeSig ek=45/45 allocs=0+0)`)
  - `falsification:hub_fanin_outgoing_edit_triggers_direct_hopcroft` (`hub(cone=50 k=58/58 adapt_ops=2,767 non_ops=3,081 alloc=0)`, `ext(tier=AcyclicConeSig k=60/60 alloc=0)`)
  - `refusal:non_closed_tail_shrink_refused_atomically` (`refused=Err(NonClosedTail { pred: 3, ctx: 0, target: 20, new_n: 16 })`, `shrunk_k=8`, `regrown_k=12/12`, `allocs=(0,0,0,0)`)
- **Oracle parity**: `all_oracle_matched = true` against `omega_codex_kernels::presentation::observers::behavioral::Moore` across Wave-1 `C = 3` scaling/edit-repair grids, Wave-2 `|C| = 8` Family A + Family B (`N in {16..1024}`), Wave-3 `dynamic_transition_updates` (`N in {64..1024}`), Wave-4 `batched_dynamic_updates` (`N in {256..4096}`), Wave-5 `cfg_heterogeneous_updates` (`N_final in {512..8192}`), and Wave-6 `cfg_lifecycle_16k_updates` (`N_peak in {1024..16384}`, plus per-step `HopcroftWorkspace` parity across all `32` steps)
- **Heap allocations**: `all_zero_alloc = true` (`0` steady-state allocations across `RefinementWorkspace`/`RadixWorkspace`, `HopcroftWorkspace`, `DynamicHopcroftWorkspace` including `extend_states_adaptive` / `extend_and_update_batch_adaptive` / `shrink_closed_tail_adaptive`, congruence checks, and two-phase quotient repair)

## Task, Comparison Class, and Cost Measure (`dynamic_transition_updates`, Wave 3)

- **Task**: Starting from a sparse modular `|C| = 8` Moore machine (`16` states per module, parity-paired across modules with `init_classes = 8`, `N in {64, 128, 256, 512, 1024}`), execute `64` single-transition mutations mixing within-class targets (`Tier 0`), acyclic backward-cone targets (`Tier 1`), and local cyclic targets (`Tier 2`), verifying canonical equivalence parity against `Moore::behavioral_partition()` after every update.
- **Comparison Class**:
  - `DynamicHopcroftWorkspace`: pre-allocated doubly-linked predecessor/member buckets, open-addressed signature hash table, Tier-0 within-class `O(1)` relinking (`withinClassUpdate_behavioralEq_iff`), Tier-1 reverse-edge Kahn DAG topological signature assignment (`outsideCone_behavioralEq_iff`), and Tier-2 collapsed cyclic-cone + exterior-supernode `HopcroftWorkspace` fallback.
  - `ScratchHopcroft` (`HopcroftWorkspace`): pre-allocated full-automaton `O(|C| * N log N)` recomputation after each transition mutation.
- **Cost Measure**: Summed counted operations (`readout_evals + transition_evals + pair_checks`), basis-point ratio `ratio_bps = 10_000 * dyn_ops_total / scratch_hopcroft_ops_total`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`dyn_max_allocs = 0`).

## Measured Wave-3 Dynamic Update Results (`wave6-report.json`, `64` updates per size)

- `N = 64` (`tiers = 42/21/1`, `classes: 8 -> 38`): `dyn_ops = 8,259` vs `scratch_hop = 224,053`, `ratio_bps = 368` (`3.68%`), `allocs = 0` (`dyn_ns = 50,200`, `hop_ns = 526,400`)
- `N = 128` (`tiers = 42/21/1`, `classes: 8 -> 38`): `dyn_ops = 8,561` vs `scratch_hop = 394,186`, `ratio_bps = 217` (`2.17%`), `allocs = 0` (`dyn_ns = 78,100`, `hop_ns = 910,700`)
- `N = 256` (`tiers = 38/24/2`, `classes: 8 -> 59`): `dyn_ops = 15,786` vs `scratch_hop = 764,117`, `ratio_bps = 206` (`2.06%`), `allocs = 0` (`dyn_ns = 132,400`, `hop_ns = 1,835,700`)
- `N = 512` (`tiers = 36/24/4`, `classes: 8 -> 85`): `dyn_ops = 33,276` vs `scratch_hop = 1,484,648`, `ratio_bps = 224` (`2.24%`), `allocs = 0` (`dyn_ns = 408,900`, `hop_ns = 4,815,300`)
- `N = 1024` (`tiers = 32/24/8`, `classes: 8 -> 120`): `dyn_ops = 80,149` vs `scratch_hop = 2,865,495`, `ratio_bps = 279` (`2.79%`), `allocs = 0` (`dyn_ns = 524,600`, `hop_ns = 6,455,400`)

## Task, Comparison Class, and Cost Measure (`batched_dynamic_updates`, Wave 4)

- **Task**: Starting from the sparse modular `|C| = 8` Moore machine (`init_classes = 8`) scaled up to `N in {256, 512, 1024, 2048, 4096}`, apply `32` multi-edge batches of `batch_size = 4` simultaneous transition mutations (`total_edits = 128` per size) across mixed within-class (`Tier 0`), joint-cone acyclic DAG (`Tier 1`), collapsed cyclic-cone (`Tier 2`), and adaptive full-Hopcroft switch (`Tier 3 DirectFullHopcroft`) regimes, verifying canonical equivalence parity against `Moore::behavioral_partition()` after every batch.
- **Comparison Class**:
  - `DynamicHopcroftWorkspace::update_transitions_batch_adaptive`: deduplicates multi-edge source/target cones before topological sorting (`batchedWithinClass_behavioralEq_iff`, `batchedOutsideCone_behavioralEq_iff`) and switches automatically from supernode collapse (`ReducedSuperNodeHopcroft`) to in-place `DirectFullHopcroft` whenever either `cone.len() == n` or `2 * (cone.len() + k) > n`.
  - `ScratchHopcroft` (`HopcroftWorkspace`): pre-allocated full-automaton `O(|C| * N log N)` recomputation once per batch.
- **Cost Measure**: Summed counted operations across the `32` batches (`dyn_ops_total` vs `scratch_hopcroft_ops_total`), `ratio_bps = 10_000 * dyn_ops_total / scratch_hopcroft_ops_total`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`dyn_max_allocs = 0`).

## Measured Wave-4 Batched Dynamic Update Results (`wave6-report.json`, `32` batches of `4` = `128` edits/size)

- `N = 256` (`tiers = 16/12/2/2`, `classes: 8 -> 111`): `dyn_ops = 64,181` vs `scratch_hop = 455,292`, `ratio_bps = 1409` (`14.09%`), `allocs = 0` (`dyn_ns = 267,200`, `hop_ns = 1,004,900`)
- `N = 512` (`tiers = 16/8/8/0`, `classes: 8 -> 182`): `dyn_ops = 150,022` vs `scratch_hop = 847,450`, `ratio_bps = 1770` (`17.70%`), `allocs = 0` (`dyn_ns = 536,800`, `hop_ns = 2,076,100`)
- `N = 1024` (`tiers = 16/8/8/0`, `classes: 8 -> 284`): `dyn_ops = 152,946` vs `scratch_hop = 1,509,317`, `ratio_bps = 1013` (`10.13%`), `allocs = 0` (`dyn_ns = 658,500`, `hop_ns = 3,463,700`)
- `N = 2048` (`tiers = 16/8/8/0`, `classes: 8 -> 203`): `dyn_ops = 133,469` vs `scratch_hop = 2,845,462`, `ratio_bps = 469` (`4.69%`), `allocs = 0` (`dyn_ns = 542,900`, `hop_ns = 6,386,100`)
- `N = 4096` (`tiers = 16/8/8/0`, `classes: 8 -> 174`): `dyn_ops = 127,855` vs `scratch_hop = 5,529,300`, `ratio_bps = 231` (`2.31%`), `allocs = 0` (`dyn_ns = 684,400`, `hop_ns = 13,978,600`)

## Task, Comparison Class, and Cost Measure (`cfg_heterogeneous_updates`, Wave 5)

- **Task**: Starting from a heterogeneous `|C| = 8` control-flow graph Moore presentation (`8` shared exit/return/unwind sinks plus variable-sized `Diamond`, `BranchTree`, `CallMesh`, and bounded `LocalLoop` procedures with `init_classes = 38`), execute `32` mixed steps scaling to `N_final in {512, 1024, 2048, 4096, 8192}` combining `16` state-slot growth + DAG exit-rewiring steps (`added_states in {128..2048}`, including sink-equivalent state clones exercising `freshState_merges_into_existing_class`), `8` within-class local jump-threading steps (`Tier 0`), and `8` bounded local-loop edge re-targeting steps (`Tier 2`), with `4` edge edits per step (`total_edge_edits = 128`). Verify canonical parity against `HopcroftWorkspace` on every step and `Moore::behavioral_partition()` on initial, midpoint, and final states (all steps when `cur_n <= 2048`).
- **Comparison Class**:
  - `DynamicHopcroftWorkspace::extend_and_update_batch_adaptive`: zero-allocation carrier growth (`old_n -> new_n`) seeding new states and cross-class edge cones (`closedCarrier_behavioralEq_iff`, `freshState_merges_into_existing_class`) followed by adaptive 4-tier repair.
  - `ScratchHopcroft` (`HopcroftWorkspace`): pre-allocated full-automaton `O(|C| * cur_n log cur_n)` recomputation at each step.
- **Cost Measure**: Summed counted operations across the `32` steps (`dyn_ops_total` vs `scratch_hopcroft_ops_total`), `ratio_bps = 10_000 * dyn_ops_total / scratch_hopcroft_ops_total`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`dyn_max_allocs = 0`).

## Measured Wave-5 CFG State-Slot Growth Results (`wave6-report.json`, `32` steps = `128` edge edits/size)

- `N = 384 -> 512` (`+128` states, `tiers = 8/16/8/0`, `classes: 38 -> 79`): `dyn_ops = 62,098` vs `scratch_hop = 625,419`, `ratio_bps = 992` (`9.92%`), `allocs = 0` (`dyn_ns = 264,900`, `hop_ns = 1,456,900`)
- `N = 768 -> 1024` (`+256` states, `tiers = 8/16/8/0`, `classes: 38 -> 92`): `dyn_ops = 78,507` vs `scratch_hop = 1,226,813`, `ratio_bps = 639` (`6.39%`), `allocs = 0` (`dyn_ns = 303,500`, `hop_ns = 2,481,200`)
- `N = 1536 -> 2048` (`+512` states, `tiers = 8/16/8/0`, `classes: 38 -> 95`): `dyn_ops = 101,163` vs `scratch_hop = 2,422,304`, `ratio_bps = 417` (`4.17%`), `allocs = 0` (`dyn_ns = 466,100`, `hop_ns = 5,382,900`)
- `N = 3072 -> 4096` (`+1024` states, `tiers = 8/16/8/0`, `classes: 38 -> 81`): `dyn_ops = 144,049` vs `scratch_hop = 4,777,090`, `ratio_bps = 301` (`3.01%`), `allocs = 0` (`dyn_ns = 438,200`, `hop_ns = 9,419,900`)
- `N = 6144 -> 8192` (`+2048` states, `tiers = 8/16/8/0`, `classes: 38 -> 81`): `dyn_ops = 229,111` vs `scratch_hop = 9,482,922`, `ratio_bps = 241` (`2.41%`, `41.4x` fewer ops), `allocs = 0` (`dyn_ns = 792,800`, `hop_ns = 21,454,300`)

## Task, Comparison Class, and Cost Measure (`cfg_lifecycle_16k_updates`, Wave 6)

- **Task**: Starting from the heterogeneous `|C| = 8` control-flow graph Moore presentation (`init_classes = 38`, `n_init in {736..11776}`), execute `32` mixed lifecycle steps scaling through `n_peak in {1024, 2048, 4096, 8192, 16384}` and compacting dead tail regions (`compacted_states in {256..4096}` across `8` shrink steps) down to `n_final in {992..15872}` alongside state-slot growth (`added_states in {512..8192}`), within-class jump-threading (`Tier 0`), and bounded local-loop re-targeting (`Tier 2`). Verify canonical parity against `HopcroftWorkspace` on every step and `Moore::behavioral_partition()` on initial, midpoint, and final states (all steps when `cur_n <= 2048`), plus atomic refusal when a prefix fails closure (`Control 13`: `NonClosedTail`).
- **Comparison Class**:
  - `DynamicHopcroftWorkspace` (`extend_and_update_batch_adaptive` + `shrink_closed_tail_adaptive`): verifies `{0..new_n}` transition closure before mutation, unlinks cross-boundary predecessors, detaches dead tail members, compacts canonical survivors onto `{0..new_n}` (`closedSubcarrier_shrink_behavioralEq_iff`), and rebuilds the pre-allocated signature hash table only when class IDs relocate.
  - `ScratchHopcroft` (`HopcroftWorkspace`): pre-allocated full-automaton `O(|C| * cur_n log cur_n)` recomputation at each step.
- **Cost Measure**: Summed counted operations across the `32` steps (`dyn_ops_total` vs `scratch_hopcroft_ops_total`), `ratio_bps = 10_000 * dyn_ops_total / scratch_hopcroft_ops_total`, wall-clock nanoseconds, and steady-state `CountingAlloc` heap allocations (`dyn_max_allocs = 0`).

## Measured Wave-6 CFG Lifecycle Compaction Results (`wave6-report.json`, `32` steps/size, `N_peak <= 16,384`)

- `N_peak = 1024` (`n: 736 -> 1024 -> 992`, `+512 / -256` states across `8` shrink steps, `tiers = 12/16/4/0`, `classes: 38 -> 96`): `dyn_ops = 80,073` vs `scratch_hop = 1,205,538`, `ratio_bps = 664` (`6.64%`), `allocs = 0` (`dyn_ns = 404,300`, `hop_ns = 2,776,500`)
- `N_peak = 2048` (`n: 1472 -> 2048 -> 1984`, `+1024 / -512` states, `tiers = 12/16/4/0`, `classes: 38 -> 91`): `dyn_ops = 128,540` vs `scratch_hop = 2,362,686`, `ratio_bps = 544` (`5.44%`), `allocs = 0` (`dyn_ns = 441,200`, `hop_ns = 4,496,500`)
- `N_peak = 4096` (`n: 2944 -> 4096 -> 3968`, `+2048 / -1024` states, `tiers = 12/16/4/0`, `classes: 38 -> 84`): `dyn_ops = 224,963` vs `scratch_hop = 4,677,515`, `ratio_bps = 480` (`4.80%`), `allocs = 0` (`dyn_ns = 467,000`, `hop_ns = 9,382,700`)
- `N_peak = 8192` (`n: 5888 -> 8192 -> 7936`, `+4096 / -2048` states, `tiers = 12/16/4/0`, `classes: 38 -> 84`): `dyn_ops = 419,523` vs `scratch_hop = 9,302,091`, `ratio_bps = 450` (`4.50%`), `allocs = 0` (`dyn_ns = 763,100`, `hop_ns = 16,714,900`)
- `N_peak = 16384` (`n: 11776 -> 16384 -> 15872`, `+8192 / -4096` states, `tiers = 12/16/4/0`, `classes: 38 -> 84`): `dyn_ops = 808,643` vs `scratch_hop = 18,551,473`, `ratio_bps = 435` (`4.35%`, `22.9x` fewer ops), `allocs = 0` (`dyn_ns = 1,429,500`, `hop_ns = 34,833,500`)

## Claim Hygiene Summary

1. **What it supports**: Across the `C = 3` aliased Moore family (`N <= 1024`), the two `|C| = 8` scratch families (`aliased_bursty_k16` and `deep_chain_splitter`), Wave-3 sparse modular single-transition updates (`N <= 1024`), Wave-4 batched adaptive 4-edge updates (`N <= 4096`), Wave-5 heterogeneous CFG carrier growth with interleaved batched edge edits (`N_final in {512..8192}`), and Wave-6 closed-subcarrier CFG lifecycle compaction up to `N_peak = 16384`, `RadixWorkspace`, `HopcroftWorkspace`, and `DynamicHopcroftWorkspace` match `Moore::behavioral_partition()` canonically at checked steps and `HopcroftWorkspace` on every step with `0` steady-state heap allocations; at `N_peak = 16384` (`N_final = 15872`, `4096` compacted states), `DynamicHopcroftWorkspace` uses `435 bps` (`4.35%`, `808,643` vs `18,551,473` ops; `1.43 ms` vs `34.83 ms`) of per-step scratch `HopcroftWorkspace` work, while Control 13 (`refusal:non_closed_tail_shrink_refused_atomically`) checks that a non-closed tail shrinkage returns `Err(NonClosedTail { pred: 3, ctx: 0, target: 20, new_n: 16 })` without partial mutation.
2. **What it does not support**: It does not establish that `DynamicHopcroftWorkspace` beats scratch `HopcroftWorkspace` on graphs whose inter-procedural backward cones reach `N / 2` (as Control 10 and Control 12 show via `DirectFullHopcroft` fallback), nor does it handle arbitrary non-contiguous interior hole compaction without closed-tail relabeling, non-deterministic transition relations, or externally extracted compiler IR traces.
3. **Narrowest defensible claim**: In these finite Moore benchmarks up to `N_peak = 16384` (`|C| = 8`), pre-allocated `RadixWorkspace`, `HopcroftWorkspace`, and `DynamicHopcroftWorkspace` achieve canonical equivalence parity with `0` steady-state heap allocations across all `13 / 13` controls; scratch `HopcroftWorkspace` drops to `0.36%` of `RadixWorkspace` ops on deep chains (`N = 1024`), single-edge dynamic repair uses `2.06%..3.68%` (`N = 64..1024`), batched 4-edge repair uses `2.31%..17.70%` (`N = 256..4096`), heterogeneous CFG growth + batched edits uses `2.41%..9.92%` (`N_final = 512..8192`), and closed-tail lifecycle grow+compact uses `4.35%..6.64%` (`N_peak = 1024..16384`) of per-step scratch `HopcroftWorkspace` ops while refusing non-closed prefix shrinkage atomically and falling back to in-place `DirectFullHopcroft` whenever `2 * (cone.len() + k) > n`.
4. **Next test needed**: Evaluate `DynamicHopcroftWorkspace` (including slot relocation beyond closed-tail suffixes if required) against real extracted AutoP/Rust/LLVM CFG transition traces at `N >= 16384` and connect executable multi-tape TM0 polynomial reductions to `dag/` bridge obligations (`OWE-54`) once upstream PRs settle.
