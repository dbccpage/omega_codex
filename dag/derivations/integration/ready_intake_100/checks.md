# Verification of the 100-result batch

The queue is the “Ready now” section of the supplied target list, starting immediately after OWE-3094. The ledger records its SHA-256 and the repository revision used to read the statements. It records source digests separately from verification outcomes. A linked implementation can support a written derivation without implying that every branch of the implementation was exercised. Repeated targets are cross-referenced in the report.

## Native and finite checks

| Check | Outcome | Scope |
|---|---:|---|
| Reasoning.QueueTerms, Lean 4.33.0 | 7 declarations | Four complete obligations and two component lemmas. Six declarations have no axiom dependencies. Only transport_link uses propext. |
| Exact Majorana integration suite | 15 passed | Finite Fock, Ising, Kitaev and tetron carriers |
| Lie algebra library and Clifford regression | 39 + 6 passed | Exact generators, group orders and symplectic fibres |
| Finite probability library | 477 passed | Regression coverage on the finite probability host |
| TFQM library | 1,050 passed | Includes Peres, conductor-12 and finite frame-function controls |
| ready_intake and ready_followup | 14 + 66 passed | Includes stabilizer distances, sparse Fock action, LP packing and the earlier Cabello vertex census |
| queue_contextuality | 1 passed | Computes the two specified discrepancy classes, replays the product section and checks a changed section |
| Independent frame replay, Python with SymPy | All assertions passed | All 256 residue triples, 49-ray constraints and deletion controls, 146 exact Cabello vertices and their four characteristic polynomials |
| Original TFQM NativeHistoryGuard | Kernel checked | The five named legality statements use propext and Quot.sound |
| Original TFQM Python controls | 106 + 27 passed | Majorana, effect valuation, sector invariance, Bell, finite frames, context parity and normalization |
| Tiles | 32 of 32 partition checks | Exact rational PPT complement, rank covers and scaled-projector identity |
| Pre-genesis scripts | 3 passed | Marking regimes, 8,424 context comparisons, Pareto minima on the two named carriers, and triangle relabelings |

From the Omega Codex repository root, with the pinned toolchains and dependencies available, run

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.QueueTerms --verify-receipt
cargo test --locked --manifest-path code/rust/tests/tfqm_majorana/Cargo.toml --test majorana_parity_algebra
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p engine_lie_theory --lib --test clifford_regression
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p tfqm_finite_probability --lib
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p theory_of_finite_qm --lib
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p theory_of_finite_qm --test ready_intake --test ready_followup --test queue_contextuality
python dag/derivations/integration/ready_intake_100/replay.py
python -B dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_3_regime_deletions.py
python -B dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_5_forcing_checks.py
python -B dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_10_post_seal_checks.py
```

The frame replay enumerates unordered residue triples **with replacement**. Distinct integer rays can have the same residue. For the Cabello calculation, the support argument in OWE-3166 reduces all real vertices to a finite search. The replay then reconstructs and checks every symmetric matrix against all 18 ray values before computing its characteristic polynomial.

The current paths follow the Rust workspace consolidation in #436. The two ready-suite digests reflect their adjusted relative module paths. The original paths and digests remain available at revision `f1dde08f8`.

## Original TFQM sources

The following commands use TFQM revision `127b1519ded2786543d727ecb666dcdf079c1795`. Run from that repository root with pytest, NumPy, SciPy, SymPy and Hypothesis available.

```sh
export PYTHONPATH=checks:code/python/src
python -m pytest -q code/python/src/majorana/test_mermin_peres_observer.py code/python/src/majorana/test_phase_fiber_cocycle.py code/python/tests/test_bell_separator_extension.py code/python/tests/test_born_effect_valuation.py code/python/tests/test_born_hermitian_valuation.py code/python/tests/test_cabello_frame.py code/python/tests/test_cabello_obstruction.py code/python/tests/test_inner_product_uniqueness.py
python -m pytest -q code/python/tests/test_e2e_frame_function_control.py code/python/tests/test_e2e_context_parity_control.py code/python/tests/test_born_normalization_lift.py
python -c "import runpy; r=runpy.run_path('code/python/src/qm/higher_entangle.py')['tiles_upb_certificate'](); assert r['partition_count']==32 and all(r[k] for k in ('scaled_projector_identity','partial_transpose_equals_state','is_ppt','is_bound_entangled'))"
mkdir -p /tmp/omega-native-history
(cd lean4 && LEAN_PATH=/tmp/omega-native-history lean -o /tmp/omega-native-history/NativeHistoryCost.olean NativeHistoryCost.lean && LEAN_PATH=/tmp/omega-native-history lean NativeHistoryGuard.lean)
```

One additional original-host integration run (`code/python/tests/test_fq_gleason_qi3_frame_functions.py`) had 12 passes and one failure. The validation JSON at that revision contains a stale SHA-256 for `checks/independent/fq-gleason-qi3-extension.py`. The present report uses the source-bound earlier Lean receipt for the Gaussian exoticQi3 example, and the independently rerun integer-residue calculation for the real-rational example. [Earlier Lean receipt](../ready_intake_25/qi3_lean_replay.json)

## Checking the ledger

Run the verifier from any directory. Supplying the attachment checks its digest and the exact queue ordering, including the resume point. Supplying the pinned TFQM checkout additionally checks the bytes of external source files. Local checks compare each full written result to its report paragraph and each input list to the incoming DAG edges. They also verify source digests, report links, passed-over IDs, target status and the four discharge edges. Both Python verifiers require assertions to be enabled.

```sh
python dag/derivations/integration/ready_intake_100/verify_ledger.py --queue /path/to/open_derivation_targets.txt --tfqm /path/to/theory_of_finite_quantum_mechanics
```

The canonical DAG validated at 3,789 nodes and 8,622 edges. The terms ledger, gap catalog, tripartite correspondence, DAG scope counts, prior-batch evidence, WDP end-to-end suite and bucket-count mutation checks passed. The committed-format native receipt reproduced all seven theorem dependencies.

## Follow-up on the upstream failure

The complete Gaussian-rational suite passed all 13 tests at receipt-era revision `091ed042e174a1c0112ffeffb5d000708064368e`. The one failure reproduced at the batch's pinned revision. On upstream main `be848a5c3858ec1babe9201464bfc3cb66a2413a`, the receipt also names paths from before the DAG reorganization. The companion repair binds the eight historical validation and assessment inputs to their current paths and digests. All 13 tests passed with the repair. Adding one newline to the current JSON fixture kept it valid JSON and caused the digest assertion to fail on that file. [Upstream repair PR](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/pull/691)
