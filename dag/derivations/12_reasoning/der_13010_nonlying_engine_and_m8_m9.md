# Report-Fibre Invariance, `Phi_1` Dichotomy Fixtures, and the Non-Lying Reasoning Gate (`DER-12802`, `DER-12910`, `DER-13010`..`DER-13013`)

## Source and Scope

- Lean modules and receipts:
  - `fm/lean/Math/BlackHoles/FibreSizeInvariance.lean` (`dag/derivations/12_black_holes/evidence/lean_receipts/fibre_size_invariance_verification.json`)
  - `../../../fm/lean/Math/Computation/PhiOneDichotomyFixtures.lean` (`dag/derivations/29_computation/evidence/lean_receipts/computation_phi_one_dichotomy_fixtures_verification.json`)
  - `fm/lean/SummarySufficiency.lean` (`dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_summary_sufficiency_verification.json`)
  - `fm/lean/Math/Reasoning/ContextualInconsistency.lean` (`dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_contextual_inconsistency_verification.json`)
  - `fm/lean/Derivations/Reasoning/JointErrorLineage.lean` (`dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_joint_error_lineage_verification.json`)
- Rust kernels and checks in `omega_codex`:
  - `code/rust/src/spine/information/{fibre_size_invariance,phi_one_dichotomy_fixtures,summary_sufficiency,contextual_inconsistency,joint_error_lineage,omega_solvers_terms_gate_bench}.rs`
  - `code/rust/checks/checks_g07/tests/{test_black_holes_and_phi1_m8_m9,test_reasoning_m10_gates}.rs`
- Engine solver port (`OWE-11000`, `OWE-11002`):
  - `anomalon/omega_engine/crates_rs/omega_solvers/src/cert_claim_terms_gate.rs` and `tests/omega_solvers/claim_terms_gate_conformance.rs`.

## Results Checked on Terms

1. **`DER-12802` (`OWE-10800`, Milestone 8 — Report-fibre cardinality invariance)**:
   - Under any reversible hidden-state bijection `pi` and visible-report bijection `tau`, report-fibre sizes, collision-pair counts, maximum fibre multiplicity, and zero-loss injectivity are invariant (`conjugated_fibre_size_eq`, `conjugated_collision_pairs_eq`), whereas a non-reversible merge inflates collision pairs (`merge_inflates_collisions`: `4 -> 28` on 8 hidden states).
2. **`DER-12910` (Milestone 9 — `Phi_1` dichotomy fixtures and certificate-check vs search gap)**:
   - Establishes zero-gap primal/dual `L_1` coboundary verification in `O(|pairs|)` exact rational operations (`zero_gap_certifies_optimal`), verifies total unimodularity and integer-potential attainment on graphic `K_4` fixtures, and exhibits a folded `det = 2` basis `[2, 0]` whose rational optimum `1` (`phi = 1/2`) strictly beats every integer multiplier (`>= 2`). Leaves general `OWE-58` and `OWE-51` (`P` vs `NP`) open.
3. **`DER-13010` (Milestone 10.3 — Summary sufficiency and refusal)**:
   - On a supplied finite carrier, the readout `v ∘ step` has a decoder through the summary `s` iff it is constant on each `s`-fibre (`summary_descent_iff_fibre_constant`). The forward direction excludes a decoder whenever two carrier entries share a summary and differ on the readout. The finite checker is characterized by `checkSummarySufficient_iff`, and `hadamard_magnitude_summary_insufficient` gives a concrete collision.
4. **`DER-13011` (Milestone 10.4 — Local consistency vs global inconsistency)**:
   - Formalizes finite claim books where every context and every pair of contexts is satisfiable yet the global intersection is empty (`threeXorBook_locally_and_pairwise_consistent_not_global`), requiring explicit obstruction refusal rather than silent overwrite.
5. **`DER-13012` + `DER-13013` (`OWE-11001`, `OWE-11000`, `OWE-11002` — Statistical error covariance, custody lineage, and Omega Engine solver gate)**:
   - Establishes exact error covariance `s (1 - s) (1 - a) (1 - b) > 0` under a shared upstream failure rate `s` (`sharedUpstream_covariance`, `sharedUpstream_not_independent`), catches source-dropping relays via an append-only `CustodyEvent` log (`source_dropping_relay_caught`), and ports the zero-float multi-gate verifier into `omega_solvers::cert_claim_terms_gate` (keeping live Woland bout runs scoped in `OWE-11000`).

## Claim Hygiene Summary

1. **What it supports**: Discharge of `OWE-10800` and `OWE-11001`, zero-float solver gate port toward `OWE-11000` and `OWE-11002`, completion of slices 10.3 and 10.4, and finite `Phi_1` basis fixtures toward `OWE-58`.
2. **What it does not support**: Resolution of `P` vs `NP` (`OWE-51`), full classification of all `Phi_1` bases (`OWE-58`), or empirical claims about external neural models.
3. **Narrowest defensible claim**: All five Lean modules check in Lean 4.33 core within `{propext, Quot.sound}`, and all Rust tests in `omega_codex` and `omega_solvers` pass with zero floating point.
4. **Next test needed**: Benchmark `cert_claim_terms_gate` across multi-stage `omega_solvers` LP/cohomology pipelines under adversarial corrupted-receipt suites.
