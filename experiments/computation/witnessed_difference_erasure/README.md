# Witnessed-Difference Erasure and Local Replacement Obstructions

Research paper workspace and reproducible evidence package investigating **`OWE-51`** (`COMP-P-VERSUS-NP-OPEN`: P versus NP relative to a Turing cost model) through **witnessed-difference erasure**—the exact phase transition between retaining a single witness bit per 3-occurrence difference report (bipartiteness / $\mathbb{Z}/2$ gauge balance) and erasing that bit (Monotone NAE-3-SAT).

> **Epistemic boundary:** **`OWE-51` remains `OPEN`.** Nothing in this package resolves $\mathsf{P}$ versus $\mathsf{NP}$ for deterministic Turing machines. Every derived result is scoped to its declared finite/constructive Lean 4.33.0 core model or exact integer replay.

## What This Experiment Asks

1. When two readout poles are held fixed (`Bool`) and each 3-occurrence report records only that some pair differs (erasing which pair witnessed the difference), how does the compatibility problem relate to `TagColouring` (`DER-192`), `SignedGraphBalance` (`DER-155`), and clocked nondeterministic computation (`LocalTableau` `DER-16200` + `SATGraphGadgets` `DER-16210`)?
2. Which $k$-ary boundary relations can finite witnessed-difference patches force, and with what interior multiplicities?
3. Can local replacement rules built from punctured Fano patches or acyclic patches decide arbitrary 3-uniform difference hypergraphs, or do explicit Fano-free linear countermodels and high-girth transparency obstructions block bounded-arity local reduction?
4. How do global pole-flip involution symmetry (`SignCancellation` `DER-12901`) and modular counting interact with erasure multiplicities?
5. Is the abstract `PolyTimeClasses.PEqualsNP` proposition (`DER-191`) determined by the four cost-model and pairing laws (`CostModel`, `PairLen`, `Projection`, `PairTransport`), or is it independent of them?
6. Is any theorem from `C:\.ana\authorization_an_incompleteness_theory` missing from `dag/derivations/29_computation/`, and what blocks `OWE-4264`?

## Package Layout

- [`paper.md`](paper.md) — Main manuscript with formal definitions, constructions, countermodels, and scope boundaries.
- [`paper_claim_ledger.md`](paper_claim_ledger.md) — Claim-to-evidence ledger (`WDE-01`–`WDE-18`) binding every claim to Lean 4.33.0 declarations, axioms, receipts, and DAG nodes.
- [`paper_change_log.md`](paper_change_log.md) — Revision, provenance, and verification log.
- [`sources/WitnessedDifferenceErasure_seed.lean`](sources/WitnessedDifferenceErasure_seed.lean) — Verbatim seed file supplied by the author.
- [`code/erasure_census.py`](code/erasure_census.py) — Zero-float exact integer Python census reproducing all patch multiplicities, `AG(2,3)` double-deletion statistics, and the 16-relation ternary clone table.
- [`evidence/erasure_census.json`](evidence/erasure_census.json) — Verified JSON output of `erasure_census.py`.
- [`evidence/lean_axiom_audit.json`](evidence/lean_axiom_audit.json) — Full `#print axioms` census across all 98 public theorems in the 5 Lean 4.33.0 modules.
- [`evidence/auth_incompleteness_audit.json`](evidence/auth_incompleteness_audit.json) — 42-file LF-SHA-256 reconciliation of `C:\.ana\authorization_an_incompleteness_theory` and offline Rust repair record for `tfqm_auth_incompleteness`.
- [`packets/owe_51_packet.json`](packets/owe_51_packet.json), [`packets/owe_4264_auth_packet.json`](packets/owe_4264_auth_packet.json) — 3,000-token Atlas selection packets generated via `ops/atlas/omega_memory.py build-packet`.

## Where the Findings Landed

All five formal Lean 4.33.0 slices landed in `lean4/Computation/`, `dag/derivations/29_computation/`, and `dag/derivation_dag.json` (total: **98 public theorems**, zero `sorryAx`, zero `Classical.choice`, zero Mathlib, all within `[propext, Quot.sound]`):

| Slice | DAG Node | Lean 4.33 Module | Theorems (0-axiom) | Derivation Card | Receipt |
|---|---|---|---:|---|---|
| 1 | `DER-44977` | `Computation.WitnessedDifferenceErasure` | 27 (10) | [`der_44977_witnessed_difference_erasure.md`](../../../dag/derivations/29_computation/der_44977_witnessed_difference_erasure.md) | [`computation_witnessed_difference_erasure_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json) |
| 2 | `DER-44978` | `Computation.DifferencePatchAlgebra` | 15 (4) | [`der_44978_difference_patch_algebra.md`](../../../dag/derivations/29_computation/der_44978_difference_patch_algebra.md) | [`computation_difference_patch_algebra_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_difference_patch_algebra_verification.json) |
| 3 | `DER-44979` | `Computation.LocalReplacementObstructions` | 17 (7) | [`der_44979_local_replacement_obstructions.md`](../../../dag/derivations/29_computation/der_44979_local_replacement_obstructions.md) | [`computation_local_replacement_obstructions_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_local_replacement_obstructions_verification.json) |
| 4 | `DER-44980` | `Computation.ErasureCountingAndBarriers` | 16 (1) | [`der_44980_erasure_counting_and_barriers.md`](../../../dag/derivations/29_computation/der_44980_erasure_counting_and_barriers.md) | [`computation_erasure_counting_and_barriers_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_erasure_counting_and_barriers_verification.json) |
| 5 | `DER-44981` | `Computation.CostModelIndependence` | 23 (0) | [`der_44981_cost_model_independence.md`](../../../dag/derivations/29_computation/der_44981_cost_model_independence.md) | [`computation_cost_model_independence_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_cost_model_independence_verification.json) |

In addition, the `29_computation` / `C:\.ana\authorization_an_incompleteness_theory` reconciliation and `tfqm_auth_incompleteness` repair landed in [`owe_4264_auth_incompleteness_replay_audit.md`](../../../dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md) and `code/rust/src/auth_incompleteness/` (32/32 offline tests passing; `OWE-4264` stays open under the DAG validator's Lean-theorem discharge requirement).

## How to Reproduce Every Check

Run from the repository root:

```pwsh
# 1. Build all 5 Lean 4.33.0 core modules
lake build Computation.WitnessedDifferenceErasure Computation.DifferencePatchAlgebra Computation.LocalReplacementObstructions Computation.ErasureCountingAndBarriers Computation.CostModelIndependence

# 2. Run the exact integer Python census (stdlib only, zero floats)
python experiments/computation/witnessed_difference_erasure/code/erasure_census.py

# 3. Verify the repaired authorization-incompleteness Rust replay packet (32/32 offline tests)
cargo test --offline --manifest-path code/rust/Cargo.toml -p tfqm_auth_incompleteness

# 4. Validate the canonical derivation DAG and Lean receipt SHA-256 bindings
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
```
