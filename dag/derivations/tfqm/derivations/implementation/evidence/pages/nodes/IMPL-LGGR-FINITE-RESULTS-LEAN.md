# IMPL-LGGR-FINITE-RESULTS-LEAN

Stage: [IMPLEMENTATION](../stages/IMPLEMENTATION.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> LggrFiniteResults.lean under lean4/quantum_mechanics: finite LGGR results only, from the QDDC, LGGR and no-go implementation-status thread. Gaps named by that thread: the l1 defect and LP dual live only in Rust, the Lean gate model is not linked to the Rust gate, and Proposition II-open stays OPEN.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Not covered by the PFP review: Prove the external Rust gate/representation and arbitrary LP/cycle refinements. Proposition II-open and physical-selection claims remain open; a census/route partition is not this proof.

## Source status

MECHANIZED in LggrFiniteResults.lean (B1, B2', B11, B11', and Part 6 LP dual 2/3 bound + gate alignment) with Rust witness

## Review

- PFP review: [dag/derivations/evidence/results/IMPL-LGGR-FINITE-RESULTS-LEAN/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json](../../../../../../dag/derivations/evidence/results/IMPL-LGGR-FINITE-RESULTS-LEAN/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `reviewed_with_targeted_native_integration`; scope effect `caveat_added`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: Actual bounded cycle sections, gate fields, triangle primal mixture and matching2/3 dual controls are exact; the conditional source-model gate equivalence and attainment arithmetic are kernel checked.
  - does not support: Prove the external Rust gate/representation and arbitrary LP/cycle refinements. Proposition II-open and physical-selection claims remain open; a census/route partition is not this proof.
  - next test: Prove the external Rust gate/representation and arbitrary LP/cycle refinements. Proposition II-open and physical-selection claims remain open; a census/route partition is not this proof.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/LggrFiniteResults.lean`

- file: [lean4/LggrFiniteResults.lean](../../../../../../lean4/LggrFiniteResults.lean)
- sha256 (`bytes`): `ce736b577beb07997dba02bd7f86f83f1ecac7ce7a569e72b6350171179f34de`
- cited in: node.lean, node.source, record TFQ-1046
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/foc035_observer_presheaf_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/foc035_observer_presheaf_lean_replay.json) (module `LggrFiniteResults`): recorded sha256 `ce736b577beb07997dba02bd7f86f83f1ecac7ce7a569e72b6350171179f34de` matches the current file; exit code 0; Lean Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/foc035_observer_presheaf_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/foc035_observer_presheaf_lean_replay.json) (module `LggrFiniteResults`): recorded sha256 `ce736b577beb07997dba02bd7f86f83f1ecac7ce7a569e72b6350171179f34de` matches the current file; exit code 0; Lean Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `LggrFiniteResults`): recorded sha256 `ce736b577beb07997dba02bd7f86f83f1ecac7ce7a569e72b6350171179f34de` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build LggrFiniteResults`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `LggrFiniteResults.lggrCycleGateAdmits_iff_section_or_zero_mass` | yes | yes | yes | Quot.sound, propext | `#print axioms LggrFiniteResults.lggrCycleGateAdmits_iff_section_or_zero_mass` |
| `LggrFiniteResults.no_joint_measure_when_holonomy_one` | yes | yes | yes | Quot.sound, propext | `#print axioms LggrFiniteResults.no_joint_measure_when_holonomy_one` |
| `LggrFiniteResults.odd_triangle_lp_dual_defect_pos` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms LggrFiniteResults.odd_triangle_lp_dual_defect_pos` |
| `LggrFiniteResults.section_exists_iff_holonomy_zero` | yes | yes | yes | Quot.sound, propext | `#print axioms LggrFiniteResults.section_exists_iff_holonomy_zero` |
| `LggrFiniteResults.totalSatWeight3_le_two_mul_mass` | yes | yes | yes | Quot.sound, propext | `#print axioms LggrFiniteResults.totalSatWeight3_le_two_mul_mass` |

- counts toward the grade: yes

### Documents and data: `dag/derivation_dag_operads.binding.yaml`

- file: [dag/derivation_dag_operads.binding.yaml](../../../../../../dag/derivation_dag_operads.binding.yaml)
- sha256 (`lf-normalised`): `06b1f1a5d5c3ce8352176b9f24625ddca34b9366d73cf88cc359dbadab5f878c`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/21_implementation_core/tfq_1046_impl_lggr_finite_results_lean.md`

- file: [dag/derivations/21_implementation_core/tfq_1046_impl_lggr_finite_results_lean.md](../../../../../../dag/derivations/21_implementation_core/tfq_1046_impl_lggr_finite_results_lean.md)
- sha256 (`lf-normalised`): `4a1893d168c050b9c44fd87f210f71c8830a5df8e1877397195d49903fbb61cb`
- generated view: listed, not counted
- cited in: record TFQ-1046
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_impl_nf002_thymus_and_lggr_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche13_ds_qm_final_16_second_witness_closure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness`

## Routes

Incoming (1):

- `IMPL-R-LGGR-FINITE-RESULTS` `DERIVED_LEAN`: [L1-OBSERVER-AXIOMS-H1-H5](L1-OBSERVER-AXIOMS-H1-H5.md) (ADMITTED_PRIMITIVE)

Outgoing (4):

- `OPS-R-LEAN-GAP` `GAP_NO_DERIVATION`: [OPS-LEAN-GAP](OPS-LEAN-GAP.md) (OPEN)
- `OPS-R-PARITY-HOLONOMY-LEAN` `DERIVED_LEAN`: [OPS-PARITY-HOLONOMY-LEAN](OPS-PARITY-HOLONOMY-LEAN.md) (PROVED_LEAN)
- `OPS-R-PR1050-ABSENCE` `RECORD_PARENT`: [OPS-PR1050-ABSENCE](OPS-PR1050-ABSENCE.md) (SOURCE_RECORD)
- `OPS-R-PUSHFORWARD-FUNCTOR-LEAN` `DERIVED_LEAN`: [OPS-PUSHFORWARD-FUNCTOR-LEAN](OPS-PUSHFORWARD-FUNCTOR-LEAN.md) (PROVED_LEAN)
