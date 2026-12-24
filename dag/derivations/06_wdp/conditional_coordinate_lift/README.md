# DER-9154 · Conditional finite lift of attained repair weights

The starting objects are a supplied finite family of oriented weighted cycles with a shared root and no other common vertices. DER-9137 attains the separate weighted repair minima with one potential. DER-9139 identifies their weights with the magnitudes of the signed charges. If the sum is positive, DER-9136 gives a refined rational representation of each normalized sector mass. This slice compares that representation with a single coordinate in a supplied scalar carrier.

For finite indexed weights `w_i` and total `M`, supply a scalar field, roots `r_i` of `w_i/M`, and pairs `u_i` of squared mass one. In the pair algebra the product of `(r_i, 0)` with `u_i` has squared mass `w_i/M`. The total is one when `M` is nonzero. Pair multiplication is associative and its squared mass is multiplicative already over the declared commutative ring. The finite conjugate coordinate pairing has the expected self-pairing and conjugate symmetry and is preserved by a supplied permutation of the index list. The closed-return comparison from DER-9153 acts by multiplication by `(0, 1)` on the encoded signed return charges. These are conditional results with the coordinate operations and sector presentation explicit.

In the shared-root instance the same potential attains every source minimum, its cost magnitudes agree with the signed charges, and the two representations give the same normalized mass in every sector. A single coordinate over Gaussian rationals still cannot represent either third in the `1:2` example of DER-9200. Agreement on mass permits distinct arrays and distinct mixed readouts.

The Rust checker searches integer-potential values from −20 through 20 on unit-price two-edge cycles with charges 9 and 16. It checks 36 phase pairs, including exact rational phases outside the quarter turns. Each comparison checks refined versus single-coordinate mass, the normalized readout of the raw-root representation, total one and preservation of the pairing by a common swap. Additional controls refuse zero total and invalid roots. A two-coordinate mixing example separates two inputs of equal squared-coordinate report.

## Comparison with TFQ-0006

The internal theorem statements and exact fixtures use finite repair and coordinate operations. The comparison below records the match to the separately pinned source. It leaves TFQ-0006's open claim and IMG-03 unchanged.

| TFQ-0006 input | What the checked Codex route supplies |
| --- | --- |
| Square-root field | The finite theorem takes a root for each ratio as data. The Rust instance checks supplied rational roots. Uniform root supply remains open. |
| Complex field | Formal pair multiplication and conjugation over a declared carrier suffice for the stated identities. Selection of a field with every required root remains open. |
| Unit phases | The proof takes norm-one pairs. A closed four-return realizes the quarter turn in the encoded carrier. A general phase group and its availability remain separate. |
| Inner product | A finite coordinate pairing follows once the coordinate algebra and one common sector index list are fixed. Its selection and positivity over a broader host require the corresponding scalar and comparison conditions. |
| Orthogonal additivity | The coordinate formula adds squared masses across the declared disjoint sectors. A general frame law is outside the declared coordinate comparison. |
| Haar-independent phases | The checked normalization identity is pointwise in the phases. A distribution on phases and the Haar hypothesis remain supplied for averaging results. |
| Linear isometric dynamics | A supplied permutation of the index list preserves the declared pairing. A positive-definite space interpretation also needs a suitable ordered scalar host and an enumeration covering the carrier. General linear dynamics remain an input. |

QM_020's algebraic normalization redundancy is the matched statement. The Lean theorem `normalized_raw_lift_readout` starts from roots of the raw weights and normalizes after squared readout. The unit-total coordinate construction instead takes roots of the normalized weights. Relating those coordinate arrays by a common scaling can require a square root of the total. The broader endpoint remains conditional on its published imports. Codex's repair weights are the absolute labelled costs of the declared cycle family. An identification with an independently supplied profile needs agreement of sector labels and of each weight.

[TFQ-0006 at `5938a7b57`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/5938a7b57/dag/derivations/08_l1_to_l2/tfq_0006_conditional_finite_hilbert_lift.md) · [QM_020 source](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/5938a7b57/dag/derivations/08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md).

[Atlas](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9154) · [DAG](../../../derivation_dag.json) · [Lean](../../../../fm/lean/Math/WitnessedDifference/ConditionalCoordinateLift.lean) · [Lean receipt](evidence/lean.json) · [Rust](../../../../code/rust/checks/checks_g07/tests/test_conditional_coordinate_lift.rs) · [DER-9153](../return_pairing_bridge/README.md).

[The complete 25-slot route and its retained branches](route.md).

## Model review

The briefs ask for proofs and countermodels under stated assumptions. The formal statements and exact checks above adjudicate the candidate claims.

| Review | Brief | Visible answer | Usage and custody |
| --- | --- | --- | --- |
| Sol design | [Brief](evidence/model_reviews/route-wave5-sol-design.prompt.md) | [Answer](evidence/model_reviews/route-wave5-sol-design.answer.md) | [Receipt](evidence/model_reviews/route-wave5-sol-design.json) |
| Sol adversary | [Brief](evidence/model_reviews/route-wave5-sol-adversary.prompt.md) | [Answer](evidence/model_reviews/route-wave5-sol-adversary.answer.md) | [Receipt](evidence/model_reviews/route-wave5-sol-adversary.json) |
| Fable scenario | [Brief](evidence/model_reviews/route-coordinate-lift-fable.prompt.md) | [Answer](evidence/model_reviews/route-coordinate-lift-fable.answer.md) | [Receipt](evidence/model_reviews/route-coordinate-lift-fable.json) |
