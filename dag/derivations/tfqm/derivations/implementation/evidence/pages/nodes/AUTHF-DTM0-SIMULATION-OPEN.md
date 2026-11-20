# AUTHF-DTM0-SIMULATION-OPEN

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `OPEN`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> DTM0 has no simulation theorem, no machine that runs encoded machines, no input or configuration encoding, no parser-to-execution agreement and no equivalence with Mathlib's Turing.TM0 or with Nat.Partrec.Code; its fuel-bounded evaluator decides only bounded runs.

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

A faithful comparison needs a finite-support tape restriction, the stay move split into Mathlib's move-or-write statements, and a halting predicate such as exists fuel with execute returning halted.

## Source status

atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md record AUTHF-26 claims OPEN; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/computability_carrier_candidates.json`

- file: [atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/computability_carrier_candidates.json](../../../../../../atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/computability_carrier_candidates.json)
- sha256 (`lf-normalised`): `4af4d2ba26a0ea47b0f184523a2d7238d4e91d317cb526968e5ebe9bcbb1d102`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1364_authf_dtm0_simulation_open.md`

- file: [dag/derivations/29_computation/tfq_1364_authf_dtm0_simulation_open.md](../../../../../../dag/derivations/29_computation/tfq_1364_authf_dtm0_simulation_open.md)
- sha256 (`lf-normalised`): `2a9108350a72b8a99db24c1e0fddc8fb34fe5e4144fb1d25b364c5a3043e631a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1364
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-AUTHF-DTM0-SIMULATION-OPEN` `GAP_NO_DERIVATION`: [AUTHF-DTM0-RULE-MACHINE](AUTHF-DTM0-RULE-MACHINE.md) (DEFINITION), [PGW-RUNS-PAST-DECLARED-BOUNDS](PGW-RUNS-PAST-DECLARED-BOUNDS.md) (OPEN)

Outgoing (0):

