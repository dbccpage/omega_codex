# PG-GEN-SAMENESS-REFINEMENTS

Stage: [GENESIS](../stages/GENESIS.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Derivations 22-25 sameness refinements (together pairs, raising terms, filled terms, filled triples) and their loop, two-way, and triangle circulation invariants are mechanized in Twentysecond..Twentyfifth and WdpBatch4.lean.

## Grade

Evidence grade **E0** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 0
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: cite at least one in-repo file that bears on the statement

## Flags

- `proved_lean_below_e3`: grade E0; 7 Lean reference(s) cited, 0 in this checkout. PROVED_LEAN below E3: no cited Lean declaration is covered by a current replay receipt.
- `proved_lean_external_only`: all 7 cited Lean reference(s) lie outside this checkout. PROVED_LEAN whose cited Lean lies only in external or sibling-atlas paths, none in this checkout.

## Imported structure

None recorded.

## Bottleneck

Claim ledgers 22-25 inventoried and sameness refinement invariants mechanized in Twentysecond..Twentyfifth and WdpBatch4.lean; continuum limits remain outside scope.

## Source status

MECHANIZED in Twentysecond..Twentyfifth Lean modules and WdpBatch4.lean

## Review

- PFP review: [dag/derivations/evidence/results/PG-GEN-SAMENESS-REFINEMENTS/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json](../../../../../../dag/derivations/evidence/results/PG-GEN-SAMENESS-REFINEMENTS/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `reviewed_with_targeted_native_integration`; scope effect `consistent`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: Actual excess/plain/together arrays, cancellation cost and bounded two-term rewriting orbits are exact; pointwise excess/cost identities are kernel checked.
  - does not support: Formalize the generated-sameness equivalence with rewriting, then address raising (23), filled terms (24) and filled triples/balance (25). Their ledgers are inspected source material, not newly verified results.
  - next test: Formalize the generated-sameness equivalence with rewriting, then address raising (23), filled terms (24) and filled triples/balance (25). Their ledgers are inspected source material, not newly verified results.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentyfifth/Balance.lean`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentyfifth/Balance.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0391
- counts toward the grade: no

### Lean: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentyfourth/Same.lean`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentyfourth/Same.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0391
- counts toward the grade: no

### Lean: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentysecond/Same.lean`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentysecond/Same.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0391
- counts toward the grade: no

### Lean: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentythird/Same.lean`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/lean4_core/Twentythird/Same.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0391
- counts toward the grade: no

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch4.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch4.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0391
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/genesis_ongoing/run_contract.md`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/run_contract.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/02_genesis/tfq_0391_sameness_refinement_ledgers.md`

- file: [dag/derivations/02_genesis/tfq_0391_sameness_refinement_ledgers.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0391_sameness_refinement_ledgers.md)
- sha256 (`lf-normalised`): `90678e6fc38d582332df86a0cf236e3b46451d017088a553aa214f1da42d79b8`
- generated view: listed, not counted
- cited in: record TFQ-0391
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_genesis_rewriting_and_sameness_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`

## Absences recorded by the TFQ records

- TFQ-0391 python: missing obligation: do not import a sameness refinement into genesis_ongoing/code until the four unread claim ledgers are inventoried
- TFQ-0391 rust: missing obligation: no Rust sameness crate was listed; do not add one from the unread ledgers

## Routes

Incoming (1):

- `PG-R-SAMENESS` `DERIVED_LEAN`: [PG-GEN-ONGOING-FEWEST-CHANGES](PG-GEN-ONGOING-FEWEST-CHANGES.md) (PROVED_LEAN)

Outgoing (0):

