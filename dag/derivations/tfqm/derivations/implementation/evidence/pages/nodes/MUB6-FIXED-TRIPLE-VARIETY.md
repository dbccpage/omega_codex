# MUB6-FIXED-TRIPLE-VARIETY

Stage: [MUTUALLY_UNBIASED_BASES](../stages/MUTUALLY_UNBIASED_BASES.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For a fixed triple T of complex 6x6 matrices and a candidate U in 72 real coordinates, each MU residual equals tr(P_{T_a,i} P_{U,j}) - 1/6, and the real zero set of the 108 MU and 72 orthonormality residuals is empty iff no U has U* U = I and |\<T_a,i, U_j\>|^2 = 1/6 for all a, i, j.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 4
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Emptiness is not established for any MU triple or uniformly over a family; a complete seven-basis family would make the variety of its first three bases nonempty (family_triple_variety_nonempty).

## Source status

atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl record MUB6-DERIV-064 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/ConcreteMubPolynomials.lean`

- file: [lean4/ConcreteMubPolynomials.lean](../../../../../../lean4/ConcreteMubPolynomials.lean)
- sha256 (`bytes`): `bbb3720eb5391c9fdd3ac7f2781cff250dde03931f564befc2472e7c92080955`
- cited in: node.lean, record TFQ-1233
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json) (module `ConcreteMubPolynomials`): recorded sha256 `bbb3720eb5391c9fdd3ac7f2781cff250dde03931f564befc2472e7c92080955` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ConcreteMubPolynomials`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `family_triple_variety_nonempty` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms family_triple_variety_nonempty` |
| `muPolynomial_eval_projector_trace` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms muPolynomial_eval_projector_trace` |
| `polynomialIdeal_le_eval_kernel_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms polynomialIdeal_le_eval_kernel_iff` |
| `polynomialVariety_eq_empty_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms polynomialVariety_eq_empty_iff` |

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

### Documents and data: `atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl`

- file: [atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl](../../../../../../atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl)
- sha256 (`lf-normalised`): `815b535641140895e823e99e201cf3314a9054db022f5a0c35be601a18663839`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/theory_of_finite_mub6.md`

- file: [atlas/archive/papers/core/mub6/theory_of_finite_mub6.md](../../../../../../atlas/archive/papers/core/mub6/theory_of_finite_mub6.md)
- sha256 (`lf-normalised`): `0e5866c8c56eb624576b512e2f51f0378271797285bb11c764a9708a234085e1`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/25_mub/tfq_1233_mub6_fixed_triple_variety.md`

- file: [dag/derivations/25_mub/tfq_1233_mub6_fixed_triple_variety.md](../../../../../../dag/derivations/25_mub/tfq_1233_mub6_fixed_triple_variety.md)
- sha256 (`lf-normalised`): `6fd5d1ecfec42178b9a53b035a2299a334538749e08d55016b68c24d4cce3096`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1233
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MUB6-FIXED-TRIPLE-VARIETY` `DERIVED_LEAN`: [MUB6-QUARTET-RAW-HADAMARD-TRANSPORT](MUB6-QUARTET-RAW-HADAMARD-TRANSPORT.md) (PROVED_LEAN), [MUB-EXACT-PROJECTORS](MUB-EXACT-PROJECTORS.md) (DEFINITION)

Outgoing (4):

- `APP-R-MUB6-180-RESIDUAL-COUNT` `DERIVED_LEAN`: [MUB6-180-RESIDUAL-COUNT](MUB6-180-RESIDUAL-COUNT.md) (PROVED_LEAN)
- `APP-R-MUB6-FOURTH-BASIS-FLAT-MOMENTS` `DERIVED_LEAN`: [MUB6-FOURTH-BASIS-FLAT-MOMENTS](MUB6-FOURTH-BASIS-FLAT-MOMENTS.md) (PROVED_LEAN)
- `APP-R-MUB6-MOMENT-EVALUATION-FLAT` `DERIVED_LEAN`: [MUB6-MOMENT-EVALUATION-FLAT](MUB6-MOMENT-EVALUATION-FLAT.md) (PROVED_LEAN)
- `APP-R-MUB6-POSITIVSTELLENSATZ-CLAIM` `GAP_NO_DERIVATION`: [MUB6-POSITIVSTELLENSATZ-CLAIM](MUB6-POSITIVSTELLENSATZ-CLAIM.md) (OPEN)
