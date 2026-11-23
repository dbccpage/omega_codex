# Witnessed-Difference Erasure and Local Replacement Obstructions

Research paper workspace and reproducible evidence package investigating **`OWE-51`** (`COMP-P-VERSUS-NP-OPEN`: P versus NP relative to a Turing cost model) through **witnessed-difference erasure**—the exact phase transition between retaining a single witness bit per 3-occurrence difference report (bipartiteness / $\mathbb{Z}/2$ gauge balance) and erasing that bit (Monotone NAE-3-SAT).

> **Epistemic boundary:** **`OWE-51` remains `OPEN`.** Nothing in this package resolves $\mathsf{P}$ versus $\mathsf{NP}$ for deterministic Turing machines. Every derived result is scoped to its declared finite/constructive Lean 4.33.0 core model or exact integer replay.

## What This Experiment Asks

1. When two readout poles are held fixed (`Bool`) and each 3-occurrence report records only that some pair differs (erasing which pair witnessed the difference), how does the compatibility problem relate to `TagColouring` (`DER-192`), `SignedGraphBalance` (`DER-155`), and clocked nondeterministic computation (`LocalTableau` `DER-16200` + `SATGraphGadgets` `DER-16210`)?
2. Which $k$-ary boundary relations can finite witnessed-difference patches force, and can every pole-flip-invariant relation of arbitrary arity $k$ be realized with **strict 3-uniform linearity** and **exact `×1` parsimony**?
3. Can local replacement rules built from punctured Fano patches or acyclic patches decide arbitrary 3-uniform difference hypergraphs, and how do **Boolean-support** (`SupportDeriv`) vs. **exact-multiplicity** (`CountDeriv`) replacement systems separate under declared `peakArity` and `totalEntries` costs?
4. How do global pole-flip involution symmetry (`SignCancellation` `DER-12901`), Fano dual-interface retraction, matchgate crossing cancellation (`4 -> 1` and `2^k -> 2`), and global binary-affine covers behave on difference diagrams?
5. How does the peak simultaneous defect along single-occurrence-flip reversal paths separate equal-size `×1` equality assemblies (chains `≤ 2` vs. stars `≥ t` vs. bounded-degree expanders such as the 3-regular Petersen graph `≥ 5`)?
6. Is the abstract `PolyTimeClasses.PEqualsNP` proposition (`DER-191`) determined by the four cost-model and pairing laws (`CostModel`, `PairLen`, `Projection`, `PairTransport`), or is it independent of them?
7. Is any theorem from `C:\.ana\authorization_an_incompleteness_theory` missing from `dag/derivations/29_computation/`, and what blocks `OWE-4264`?

## Package Layout

- [`paper.md`](paper.md) — Main manuscript with formal definitions, constructions, countermodels, and scope boundaries (`v0.4`).
- [`paper_claim_ledger.md`](paper_claim_ledger.md) — Claim-to-evidence ledger (`WDE-01`–`WDE-34`) binding every claim to Lean 4.33.0 declarations, axioms, receipts, and DAG nodes.
- [`paper_change_log.md`](paper_change_log.md) — Revision, provenance, and verification log (`v0.1`–`v0.4`).
- [`sources/WitnessedDifferenceErasure_seed.lean`](sources/WitnessedDifferenceErasure_seed.lean) — Verbatim seed file supplied by the author.
- [`sources/review_526_witnesses/`](sources/review_526_witnesses/README.md) & [`sources/fano_retraction_gambit/`](sources/fano_retraction_gambit/README.md) — Verbatim PR #526 review companion bundles (`check_526.py`, `Review526.lean`, `check_gambit.py`, `FanoRetractionProbe.lean`, `expected.json`).
- [`code/erasure_census.py`](code/erasure_census.py) — Zero-float exact integer Python census reproducing patch multiplicities, `AG(2,3)` double-deletion statistics, and the baseline 16-relation ternary clone table (`9` linear, `7` non-linear).
- [`evidence/erasure_census.json`](evidence/erasure_census.json) — Verified JSON output of `erasure_census.py`.
- [`evidence/lean_axiom_audit.json`](evidence/lean_axiom_audit.json) — Full `#print axioms` census across all `330` public theorems in the `13` Lean 4.33.0 modules.
- [`evidence/auth_incompleteness_audit.json`](evidence/auth_incompleteness_audit.json) & [`evidence/auth_incompleteness_formal_replay.json`](evidence/auth_incompleteness_formal_replay.json) — 42-file LF-SHA-256 reconciliation of `C:\.ana\authorization_an_incompleteness_theory`, offline Rust repair record, and explicit Lean 4.35.0 `auth_incompleteness_replay --formal-replay` `PASS` receipt.
- [`packets/owe_51_packet.json`](packets/owe_51_packet.json), [`packets/owe_4264_auth_packet.json`](packets/owe_4264_auth_packet.json) — 3,000-token Atlas selection packets generated via `ops/atlas/omega_memory.py build-packet`.

## Where the Findings Landed

All thirteen formal Lean 4.33.0 slices landed in `lean4/Computation/`, `dag/derivations/29_computation/`, and `dag/derivation_dag.json` (total: **330 public theorems**, **68** with 0 axioms `[]`, zero `sorryAx`, zero `Classical.choice`, zero Mathlib, all within `[propext, Quot.sound]`):

| Slice | DAG Node | Lean 4.33 Module | Theorems (0-axiom) | Derivation Card | Receipt |
|---|---|---|---:|---|---|
| 1 | `DER-44977` | `Computation.WitnessedDifferenceErasure` | 27 (10) | [`der_44977_witnessed_difference_erasure.md`](../../../dag/derivations/29_computation/der_44977_witnessed_difference_erasure.md) | [`computation_witnessed_difference_erasure_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json) |
| 2 | `DER-44978` | `Computation.DifferencePatchAlgebra` | 15 (4) | [`der_44978_difference_patch_algebra.md`](../../../dag/derivations/29_computation/der_44978_difference_patch_algebra.md) | [`computation_difference_patch_algebra_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_difference_patch_algebra_verification.json) |
| 3 | `DER-44979` | `Computation.LocalReplacementObstructions` | 17 (7) | [`der_44979_local_replacement_obstructions.md`](../../../dag/derivations/29_computation/der_44979_local_replacement_obstructions.md) | [`computation_local_replacement_obstructions_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_local_replacement_obstructions_verification.json) |
| 4 | `DER-44980` | `Computation.ErasureCountingAndBarriers` | 16 (1) | [`der_44980_erasure_counting_and_barriers.md`](../../../dag/derivations/29_computation/der_44980_erasure_counting_and_barriers.md) | [`computation_erasure_counting_and_barriers_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_erasure_counting_and_barriers_verification.json) |
| 5 | `DER-44981` | `Computation.CostModelIndependence` | 23 (0) | [`der_44981_cost_model_independence.md`](../../../dag/derivations/29_computation/der_44981_cost_model_independence.md) | [`computation_cost_model_independence_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_cost_model_independence_verification.json) |
| 6 | `DER-44982` | `Computation.ParsimoniousPatchAlgebra` | 20 (4) | [`der_44982_parsimonious_patch_algebra.md`](../../../dag/derivations/29_computation/der_44982_parsimonious_patch_algebra.md) | [`computation_parsimonious_patch_algebra_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json) |
| 7 | `DER-44983` | `Computation.FanoRetractionAndMatchgates` | 29 (11) | [`der_44983_fano_retraction_and_matchgates.md`](../../../dag/derivations/29_computation/der_44983_fano_retraction_and_matchgates.md) | [`computation_fano_retraction_and_matchgates_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_fano_retraction_and_matchgates_verification.json) |
| 8 | `DER-44984` | `Computation.ReplacementCostAndReversalBarrier` | 26 (3) | [`der_44984_replacement_cost_and_reversal_barrier.md`](../../../dag/derivations/29_computation/der_44984_replacement_cost_and_reversal_barrier.md) | [`computation_replacement_cost_and_reversal_barrier_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_replacement_cost_and_reversal_barrier_verification.json) |
| 9 | `DER-44985` | `Computation.WitnessedOccurrenceCost` | 21 (10) | [`der_44985_witnessed_occurrence_cost.md`](../../../dag/derivations/29_computation/der_44985_witnessed_occurrence_cost.md) | [`computation_witnessed_occurrence_cost_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_occurrence_cost_verification.json) |
| 10 | `DER-44986` | `Computation.LinearMachineCompiler` | 20 (0) | [`der_44986_linear_machine_compiler.md`](../../../dag/derivations/29_computation/der_44986_linear_machine_compiler.md) | [`computation_linear_machine_compiler_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_linear_machine_compiler_verification.json) |
| 11 | `DER-44987` | `Computation.OracleTapeBGS` | 21 (0) | [`der_44987_oracle_tape_bgs.md`](../../../dag/derivations/29_computation/der_44987_oracle_tape_bgs.md) | [`computation_oracle_tape_bgs_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_oracle_tape_bgs_verification.json) |
| 12 | `DER-44988` | `Computation.CountDerivLowerBounds` | 34 (2) | [`der_44988_count_deriv_lower_bounds.md`](../../../dag/derivations/29_computation/der_44988_count_deriv_lower_bounds.md) | [`computation_count_deriv_lower_bounds_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json) |
| 13 | `DER-44989` | `Computation.ExplicitExpanderFamily` | 61 (16) | [`der_44989_explicit_expander_family.md`](../../../dag/derivations/29_computation/der_44989_explicit_expander_family.md) | [`computation_explicit_expander_family_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_explicit_expander_family_verification.json) |

In addition, the `29_computation` / `C:\.ana\authorization_an_incompleteness_theory` reconciliation, `tfqm_auth_incompleteness` repair, and explicit Lean 4.35.0 formal-replay receipt landed in [`owe_4264_auth_incompleteness_replay_audit.md`](../../../dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md) and `code/rust/src/auth_incompleteness/` (32/32 offline tests passing + `auth_incompleteness_replay --formal-replay` `PASS`; `OWE-4264` stays open under the DAG validator's Lean-theorem discharge requirement).

## How to Reproduce Every Check

Run from the repository root:

```pwsh
# 1. Build all 13 Lean 4.33.0 core modules (plus StandardTapeClasses)
lake build Computation.WitnessedDifferenceErasure Computation.DifferencePatchAlgebra Computation.LocalReplacementObstructions Computation.ErasureCountingAndBarriers Computation.CostModelIndependence Computation.ParsimoniousPatchAlgebra Computation.FanoRetractionAndMatchgates Computation.ReplacementCostAndReversalBarrier Computation.WitnessedOccurrenceCost Computation.LinearMachineCompiler Computation.OracleTapeBGS Computation.CountDerivLowerBounds Computation.ExplicitExpanderFamily Computation.StandardTapeClasses

# 2. Run the exact integer Python replays (stdlib only, zero floats)
python experiments/computation/witnessed_difference_erasure/code/erasure_census.py
python experiments/computation/witnessed_difference_erasure/sources/review_526_witnesses/check_526.py
python experiments/computation/witnessed_difference_erasure/sources/fano_retraction_gambit/check_gambit.py

# 3. Verify the repaired authorization-incompleteness Rust replay packet and explicit Lean 4.35.0 formal replay
cargo test --offline --manifest-path code/rust/Cargo.toml -p tfqm_auth_incompleteness
cargo run --offline --manifest-path code/rust/Cargo.toml -p tfqm_auth_incompleteness --bin auth_incompleteness_replay -- --formal-replay

# 4. Validate the canonical derivation DAG and Lean receipt SHA-256 bindings
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
```
