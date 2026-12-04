# HYP-B2 / Finding B-5 F2 Incremental Repair Benchmark Record

- **Source / Branch Base**:
  - Wave 2 base: `omega_codex` @ `5b9d46e5`, `fm/lean/Math/WitnessedDifference/IncrementalF2Repair.lean` (Parts 1-3 + Part 6 `CoupledChain`), `code/rust/checks/checks_g04/src/bin/bench_incremental_repair.rs`.
  - Wave 3 extension: `omega_codex_wave3` (branched from `8f2c7c84`), `fm/lean/Math/WitnessedDifference/IncrementalF2Repair.lean` (Part 7 multi-step `CoupledEdit` trace & diamond shears), `bench_incremental_repair.rs` (`coupled_fuzz_runs`).
- **Reproduce**:
  - `lake build WitnessedDifference.IncrementalF2Repair`
  - `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g04 --test test_bench_incremental_repair`
  - `cargo test --offline --release --manifest-path code/rust/Cargo.toml -p checks_g04 --test test_bench_incremental_repair -- --include-ignored`
  - `cargo run --offline --release --quiet --manifest-path code/rust/Cargo.toml -p checks_g04 --bin bench_incremental_repair -- --json > dag/derivations/integration/benchmarks/2026-11-14_hyp_b2_p1/report.json`

## Task, Comparison Class, and Cost Measure (`coupled_d0_d1_runs` & `coupled_fuzz_runs`)

- **Task**: Starting from bit-packed cellular 2-torus `(D0, D1)` complexes (`N in {16, 32, 64, 128, 256, 512}` vertices, `2N` edges, `N` plaquettes; square `l x l` tori at `N in {16, 64, 256}` and `2l x l` tori at `N in {32, 128, 512}`, checked initially for `D1 * D0 = 0 mod 2`), execute:
  1. `coupled_d0_d1_runs`: `16` coupled edge shears per size (`8` flat `GaugeExact` + `8` obstructed `GlobalH1`) updating `rowAdd(D0, dst, src)`, adjoint `colAdd(D1, src, dst)`, and cochain `vecAddBit(A, dst, src)`, checking `D1' * D0' = 0 mod 2` and `D1' * A' = 0 mod 2`, classifying `A'`, and refusing uncoupled/mismatched or non-flat edits with `ChainLawViolation { cell, vertex }` / `NonFlatCochain { cell }` and atomic rollback.
  2. `coupled_fuzz_runs`: `256` mixed deterministic-PRNG steps per size (`N in {16, 32, 64, 128, 256}` vertices) interleaving coupled `(D0, D1, A)` edge shears (`rowAdd`/`colAdd` + cochain transport), gauge shifts (`A' = A + D0 * chi`, exact-checked preservation), flat cochain deltas (`A' = A + delta` with `D1 * delta = 0 mod 2`), and adversarial invalid edits (uncoupled `D0`-only or `D1`-only shears violating `D1 * D0 = 0 mod 2`, and non-flat `delta` with `D1 * delta != 0 mod 2`) testing refusal + exact atomic rollback.
- **Comparison Class**:
  - `CoupledRepairWorkspace`: bit-packed `D0`, `D1`, touched-face incremental chain-law diff check, exact `D1' * A' = 0 mod 2` check prior to basis mutation (so refusals roll back `D0`, `D1`, `A`, and pivot basis atomically), `O(n_e)` adjoint `aug` column update preserving `L = U * D0` RREF, and `solve_or_separate_counted`, running with `0` steady-state heap allocations.
  - `ScratchCoupledCheck`: full scratch recomputation checking `D1' * D0' = 0 mod 2` across all `(cell, vertex)` entries, full `D0'` Gauss-Jordan RREF, `D1' * A' = 0 mod 2`, and `solve_or_separate_counted`.
- **Cost Measure**: Deterministic 64-bit word/bit operation counter (`word_ops`), basis-point ratio `ratio_bps = round(10_000 * inc_word_ops_total / scratch_word_ops_total)` against the `< 2000 bps` (`< 20%`) gate, and steady-state `CountingAlloc` heap allocation count/bytes.

## Measured Coupled `(D0, D1)` Results (`report.json`)

- `N = 16` (`E = 32, F = 16`, `16` steps): `inc = 2,759` vs `scratch = 32,383`, `ratio_bps = 852` (`8.52%`), `allocs = 0`, `rollback_ok = true`.
- `N = 32` (`E = 64, F = 32`, `16` steps): `inc = 5,121` vs `scratch = 123,216`, `ratio_bps = 416` (`4.16%`), `allocs = 0`, `rollback_ok = true`.
- `N = 64` (`E = 128, F = 64`, `16` steps): `inc = 15,104` vs `scratch = 680,370`, `ratio_bps = 222` (`2.22%`), `allocs = 0`, `rollback_ok = true`.
- `N = 128` (`E = 256, F = 128`, `16` steps): `inc = 49,626` vs `scratch = 4,262,003`, `ratio_bps = 116` (`1.16%`), `allocs = 0`, `rollback_ok = true`.
- `N = 256` (`E = 512, F = 256`, `16` steps): `inc = 180,968` vs `scratch = 28,294,108`, `ratio_bps = 64` (`0.64%`), `allocs = 0`, `rollback_ok = true`.
- `N = 512` (`E = 1024, F = 512`, `16` steps): `inc = 681,391` vs `scratch = 213,297,507`, `ratio_bps = 32` (`0.32%`), `allocs = 0`, `rollback_ok = true`.

## Measured Multi-Step Coupled Edit Fuzz Results (`coupled_fuzz_runs`, `report.json`)

- `N = 16` (`E = 32, F = 16`, `256` steps: `113` shears, `46` gauge shifts, `50` cocycle shifts, `47` refused; `48` flat / `161` obstructed): `inc = 28,638` vs `scratch = 430,336`, `ratio_bps = 665` (`6.65%`), `inc_alloc_calls = 0`, `chain_law_failures = 0`, `verdict_mismatches = 0`, `witness_failures = 0`, `rollback_failures = 0`.
- `N = 32` (`E = 64, F = 32`, `256` steps: `118` shears, `43` gauge shifts, `46` cocycle shifts, `49` refused; `50` flat / `157` obstructed): `inc = 53,522` vs `scratch = 1,613,494`, `ratio_bps = 332` (`3.32%`), `inc_alloc_calls = 0`, `chain_law_failures = 0`, `verdict_mismatches = 0`, `witness_failures = 0`, `rollback_failures = 0`.
- `N = 64` (`E = 128, F = 64`, `256` steps: `94` shears, `59` gauge shifts, `45` cocycle shifts, `58` refused; `43` flat / `155` obstructed): `inc = 131,118` vs `scratch = 7,648,876`, `ratio_bps = 171` (`1.71%`), `inc_alloc_calls = 0`, `chain_law_failures = 0`, `verdict_mismatches = 0`, `witness_failures = 0`, `rollback_failures = 0`.
- `N = 128` (`E = 256, F = 128`, `256` steps: `112` shears, `36` gauge shifts, `58` cocycle shifts, `50` refused; `85` flat / `121` obstructed): `inc = 534,033` vs `scratch = 45,457,067`, `ratio_bps = 117` (`1.17%`), `inc_alloc_calls = 0`, `chain_law_failures = 0`, `verdict_mismatches = 0`, `witness_failures = 0`, `rollback_failures = 0`.
- `N = 256` (`E = 512, F = 256`, `256` steps: `91` shears, `64` gauge shifts, `59` cocycle shifts, `42` refused; `46` flat / `168` obstructed): `inc = 1,599,102` vs `scratch = 328,959,576`, `ratio_bps = 49` (`0.49%`), `inc_alloc_calls = 0`, `chain_law_failures = 0`, `verdict_mismatches = 0`, `witness_failures = 0`, `rollback_failures = 0`.

## Claim Hygiene Summary

1. **What it supports**: On oriented 2-tori of size `N in {16, 32, 64, 128, 256, 512, 1024, 2048}` edges across `10,000` localized cochain edits (`w in {1, 2, 3}`), the precomputed dual-basis updater maintains exact `F2` witness parity with full scratch Gauss-Jordan (`verdict_mismatches = 0`, `witness_failures = 0`, `inc_alloc_calls = 0`), passing `< 20%` (`< 2000 bps`) steady-state word-ops from `N = 16` upward. On rank-one `D0` row updates (`woodbury_d0_updates`), it crosses `< 20%` from `N = 32` (`974 bps`, down to `42 bps` at `N = 512`) with `0` steady-state allocations. On coupled `(D0, D1)` shear sequences (`coupled_d0_d1_runs`, `N in {16..512}` vertices) and `256`-step mixed trace fuzzing (`coupled_fuzz_runs`, `N in {16..256}` vertices, interleaving coupled shears, gauge shifts, checked cocycle deltas, and refused invalid edits), `CoupledRepairWorkspace` matches full scratch `(D0', D1')` Gauss-Jordan + chain-law verification (`chain_law_failures = 0`, `verdict_mismatches = 0`, `witness_failures = 0`, `rollback_failures = 0`, `inc_alloc_calls = 0`), stays under `< 20%` from `N = 16` (`852 bps` / `665 bps`, down to `32 bps` at `N = 512` and `49 bps` at `N = 256`), and refuses uncoupled/mismatched or non-flat edits with `ChainLawViolation { cell, vertex }` / `NonFlatCochain { cell }` and atomic state rollback.
2. **What it does not support**: Does not establish speedup for single-shot (`K = 1`) unamortized runs (explicitly falsified by control `falsification:single_shot_unamortized_k1`), dense non-local perturbations (`w >= 4` outside local repair radius, explicitly refused), general simultaneous `D0` + `D1` non-shear topology surgery outside the declared coupled shear, gauge shift, and flat cochain delta vocabulary, arbitrary non-F2 rings/fields, or hardware wall-clock bounds outside this counted word-op model.
3. **Narrowest defensible claim**: In this finite F2 benchmark setting, incremental dual-basis maintenance for localized cochain edits (`N >= 16` edges), single-row `D0` updates (`N >= 32` edges), coupled `(D0, D1)` shear sequences (`N in {16..512}` vertices, `< 1.2%` scratch ops at `N >= 128`), and `256`-step mixed coupled traces (`N in {16..256}` vertices, `665 bps` down to `49 bps`) preserves exact witness, chain-law, and atomic rollback parity against full scratch elimination with zero steady-state heap allocations under the `< 20%` word-op gate.
4. **Next test needed**: Measure hardware wall-clock cycle latency on sparse-compressed `n_v > 1024` complexes and multi-edge coupled boundary rewrites combining simultaneous `D1` face subdivision and `D0` vertex splits.
