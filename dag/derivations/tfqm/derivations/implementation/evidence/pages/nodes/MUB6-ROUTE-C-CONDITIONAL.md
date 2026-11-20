# MUB6-ROUTE-C-CONDITIONAL

Stage: [MUTUALLY_UNBIASED_BASES](../stages/MUTUALLY_UNBIASED_BASES.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Over the opaque interface types Basis and is_mutually_unbiased, the premise that every pairwise MU seven-basis family contains a triple in InFourierDitaChart implies NoCompleteMUB6; so does a landing map CompleteMUB6 -\> RouteCCompleteMUBFamily.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- FourierTripleLandingPremise (open)
- InFourierDitaChart certified-domain membership with analytic soundness of the global partition tree (supplied)
- Concrete interpretation of the opaque Basis and MU predicates (absent)

## Bottleneck

Discharge the landing premise from concrete complex MU data and give the opaque Basis type a concrete interpretation; earlier unconditional Route C statements are withdrawn.

## Source status

atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl record MUB6-C05 claims CONDITIONAL; audited status CONDITIONAL

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/RouteCFourierLandingBypass.lean`

- file: [lean4/RouteCFourierLandingBypass.lean](../../../../../../lean4/RouteCFourierLandingBypass.lean)
- sha256 (`bytes`): `b46c397411b1baa513abfe191915fa9570b20dd180497bc456edf6e2aa2c84fd`
- cited in: node.lean, record TFQ-1257
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json) (module `RouteCFourierLandingBypass`): recorded sha256 `b46c397411b1baa513abfe191915fa9570b20dd180497bc456edf6e2aa2c84fd` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build RouteCFourierLandingBypass`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `no_complete_mub6_of_fourier_triple_landing` | yes | yes | yes | propext | `#print axioms no_complete_mub6_of_fourier_triple_landing` |
| `no_complete_mub6_via_route_c` | yes | yes | yes | propext | `#print axioms no_complete_mub6_via_route_c` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/mub6.md`

- file: [atlas/archive/papers/core/mub6/mub6.md](../../../../../../atlas/archive/papers/core/mub6/mub6.md)
- sha256 (`lf-normalised`): `31ddd89d2594bb5ad401aadb99a3a91edb6ea8e33158386031a40b1dc36f7223`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/mub6_claim_ledger.md`

- file: [atlas/archive/papers/core/mub6/mub6_claim_ledger.md](../../../../../../atlas/archive/papers/core/mub6/mub6_claim_ledger.md)
- sha256 (`lf-normalised`): `b4860d325cad8aba746008e05faad7679f560d99e9967da0503ce80d2af36807`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/25_mub/tfq_1257_mub6_route_c_conditional.md`

- file: [dag/derivations/25_mub/tfq_1257_mub6_route_c_conditional.md](../../../../../../dag/derivations/25_mub/tfq_1257_mub6_route_c_conditional.md)
- sha256 (`lf-normalised`): `db34def859d9a19713c7e6493234e609e8d739034108187fc1e46f27a469772f`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1257
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MUB6-ROUTE-C-CONDITIONAL` `CONDITIONAL_ON_IMPORT`: [MUB6-GLUING-G3-OPAQUE](MUB6-GLUING-G3-OPAQUE.md) (PROVED_LEAN), [MUB6-GLOBAL-OBLIGATIONS](MUB6-GLOBAL-OBLIGATIONS.md) (OPEN)

Outgoing (1):

- `APP-R-MUB6-ROUTE-C-LANDING-CLAIM` `GAP_NO_DERIVATION`: [MUB6-ROUTE-C-LANDING-CLAIM](MUB6-ROUTE-C-LANDING-CLAIM.md) (OPEN)
