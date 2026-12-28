# CODA-A absorption into Aleph

**Decision for review.** The additive results can be absorbed by reproof over existing Aleph interfaces. The missing work is to connect projection residuals, image classes and arbitrary subgroups. Keep the scalar and distance arguments at their source evidence levels. This plan makes no change to the mathematics, code, ownership or authorization.

Jeremy commissioned the audit on 2026-12-28. This revision reviews [PR #1787](https://github.com/dbccpage/omega_codex/pull/1787) at `e7ea3accbe1f982ed9dcf729359c5d53bc681363` against main `4ff48fcc3c063f9f2823e31dca3b6192528e0748`. AuthorityEffect: None.

## Existing results and the remaining gap

The [source ledger](paper_claim_ledger.md) has **15 rows**, counting A-T4a and A-T4b separately. One is retired. Ten of the remaining 14 carry the additive definitions and results through A-T7. The other four cover distance, scope and two computations. I found no complete binding of this family in the [ANA-000 ledger](../ANA-000-ALEPH/paper_claim_ledger.md) or [Lean map](../ANA-000-ALEPH/paper_lean_reference_map.yaml). A name search cannot rule out equivalent statements under other names.

The [Aleph library root](../../fm/lean/Aleph.lean) imports all four modules below. The first two use the namespace `PreMssn.Homology`. Searching only for declarations named `Aleph.*` or `Coda.A.*` misses them.

| Existing source | What it supplies | What CODA-A still needs |
|---|---|---|
| [Homology](../../fm/lean/Aleph/0.4.4.0.62.Homology.lean#L35-L173) | `AddHom` over `Lean.Grind.AddCommGroup`, `map_sub`, `imageSetoid`, `ImageQuotient`, its group structure, `quotientProjection` and both class tests | Relate `ImageRel C x y` (some z satisfies x = y + C z) to x − y ∈ im C and equality of residuals. |
| [FreeAbelian](../../fm/lean/Aleph/0.4.4.0.54.FreeAbelian.lean#L154-L182) | `AddHom.comp`, identity, zero and `quotientDescend`. When g kills the image of f, this gives an additive factor on the image quotient, with all three groups in one universe. | Construct the residual map, show it kills im C and prove the section laws. A-T7 also needs independent codomain universes and function uniqueness. |
| [ZeroEquivalence](../../fm/lean/Aleph/0.0.2.1.1.ZeroEquivalence.lean#L93-L122) | `OmegaCodex.ZeroEquivalence.unaryFactor`, `unaryFactor_mk`, `unaryFactor_unique` and `unary_descends_iff` apply to **any** setoid, including `imageSetoid`. | Derive congruence from the subgroup and kernel terms. [QuotientDescent](../../fm/lean/Aleph/0.2.3.1.0.QuotientDescent.lean#L27) separately addresses observer classes. |
| [ResidualDistance](../../fm/lean/Aleph/0.4.1.13.5.ResidualDistance.lean#L425-L501) | `projResidual` subtracts integer lists. `proj_residual_zero_iff_fixed` tests ℓ¹ zero given matching lengths. `repair_zero_iff_proj_residual_zero` adds fixed-set agreement on that length and compatibility with negation at x. | The group theorem has no list or length terms. The finite rational minimum in A-T9 needs a separate argument. |

## What to transfer

Use the [paper](paper.md), [Lean claim map](docs/lean_claim_map.md) and [companion source](lean4/A.lean) together. The paper uses modules over a field. The companion defines its own additive group and a `LinearMap` carrying only a function and preservation of addition. It derives preservation of zero. Aleph's `AddHom` stores that law. The representations differ, so the following are mathematical translations. No imported proof changes type by renaming it.

Write r(x) = x − Cx for an additive endomorphism C, and π for the relevant quotient projection. Source declaration names below are relative to `Coda.A`. A-D1 and A-D2 are definitions. The companion proves the listed additive statements of A-T1 through A-T7.

| ID | Companion evidence | Required content in Aleph |
|---|---|---|
| A-D1 | `residual`, `decomposition` | Define r and prove x = Cx + r(x) for every C. |
| A-D2 | Explicit hypothesis only | State C(Cy) = Cy for every y wherever required. |
| A-T1 | `residual_zero_iff` | r(x) = 0 iff Cx = x, even without A-D2. |
| A-T2 | `residual_in_kernel` | Under A-D2, C(r(x)) = 0. |
| A-T3 | `residual_idempotent` | Under A-D2, r(r(x)) = r(x). |
| A-T4a | `range_fixed_iff` | Under A-D2, x ∈ im C iff Cx = x. |
| A-T4b | `direct_sum_decomposition`, `direct_sum_unique` | Under A-D2, produce both components. Every x = u + v with u ∈ im C and Cv = 0 has u = Cx and v = r(x). |
| A-T5 | `residual_transport` | For additive T from V to W with TC = DT, T(r(x)) = Tx − D(Tx). Keep independent universes and omit idempotence. |
| A-T6 | `quotient_residual_iff`, `quotient_section` | Under A-D2, x − y ∈ im C iff r(x) = r(y). On V/im C prove s(πx) = r(x), π(s(q)) = q and C(s(q)) = 0. |
| A-T7 | `quotient_universal` | For every additive subgroup R of V and additive f from V to W killing R, there is a unique **function** g on V/R with g(πx) = f(x). |

**A-T6.** Use `quotient_class_eq_iff` and the difference form of `ImageRel`. Apply `quotientDescend` to the additive residual, then prove the right inverse and kernel law on representatives. Merely choosing a representative would leave the right inverse unchecked.

**A-T7.** The [source quotient](lean4/A.lean#L232-L264) uses `Quot` on R(x − y). Its `Submodule` stores closure under zero, addition and negation. Present R by the inclusion i of its subtype into V, with a scoped group instance if needed. Use `ImageQuotient i` as V/R and `quotientProjection i` as π. Prove `π x = π y ↔ R (x − y)` via `quotient_class_eq_iff` and `ImageRel i x y ↔ R (x − y)`. For factorization, derive f(x) = f(y) from f(x − y) = 0 using `AddHom.map_sub`. Apply the generic unary factor and uniqueness lemmas to this setoid with W in an independent universe. An arbitrary image presentation alone leaves the subgroup translation unproved. The Lean source quantifies over **all functions** competing with g. Scalar linearity remains a prose argument with rational matrix checks.

## Evidence that stays with the companion

| ID | Status and boundary |
|---|---|
| A-T8 | Retired commitment, **NOT A THEOREM**. Preserve the historical entry only. |
| A-T9 | **PROSE PROOF / FINITE CHECKS**. In finite rational coordinate spaces with ℓ¹ cost, C² = C and im C = im d₀, the minimum of ‖x − d₀f‖₁ over all rational repairs f is positive iff r(x) ≠ 0. Replacing x by x − d₀f preserves the residual vector and the minimum distance. A-T6 supplies the class representative. See [§5.1](paper.md#L268-L308) and the [retention tests](code/tests/test_a_t9_retention.py). |
| A-S1 | **INTERPRETIVE SCOPE FENCE**. [`CodaA.residual_not_auth`](lean4/D01D02Records.lean) separates local constructors. Residual data supply neither a decision nor provenance. |
| COMP-01 | **PYTHON-TESTED INSTANCE**. [Exact rational procedures](code/coda_a_core.py) stay in ANA-101. |
| COMP-02 | **PYTHON-TESTED INSTANCE**. The finite cochain classifier, complex checks and exact quotient solver stay with that code. |

Two checks distinguish the A-T9 terms. For C = I, d₀ = 0 and x = 1, the residual vanishes while the minimum is 1. This blocks dropping image agreement. With C(a,b) = (a + 2b,0), x = (0,1) and repairs along the first axis, the representative (−2,1) has norm 3 while the minimum is 1. This blocks identifying the representative's norm with the quotient distance.

## Implementation boundary and acceptance

1. Give the additive development one active, numbered Aleph module and a distinct namespace. Import the existing interfaces directly. Register it in `fm/lean/Aleph.lean` and check the relevant Lake target. Avoid a second group, map or quotient library, forwarding shims, Mathlib and Std.
2. Incorporate the translated statements and proof outline into the active [ANA-000 paper](../ANA-000-ALEPH/paper.md). Bind each source ID to its actual terms, owner and evidence in the ledger and Lean reference map. Record definitions, hypotheses and proof results separately. Update the change log and affected dependency records. Leave the canonical Projection Obstruction manuscript and historical evidence unchanged.
3. Retain [ANA-101](lean4/A.lean) and [ANA-109](../ANA-109-CODA-GTLA/lean4/A.lean) as standalone companion evidence. Both files have Git blob `a0134daeb466058d67cf0776a41a5659a12cc156`. Each package imports A from Algebra and Census, with Core depending on Algebra. Record both source paths, their dependency and the new reusable owner in ANA-000’s active claim ledger, Lean map and migration ledger. ANA-109 already labels A as vendored. Its release manifests cover its ledger and claim map, so keep the deposit intact. Preserve both standalone builds. This scope leaves the physical copies in place.
4. Verify the new module, importing target, import boundary and actual declaration dependencies on the pinned toolchain. Check for proof gaps and unexpected axioms. Test the missing-term cases and cross-universe uses. Report commands, revisions, exits and open obligations. A link alone does not establish absorption.

## Review checks and limits

On the reviewed tree, the following targeted builds passed with Lean 4.35.0 from `fm/lean`.

```sh
lake build 'Aleph.«0.4.4.0.54.FreeAbelian»'
lake build 'Aleph.«0.0.2.1.1.ZeroEquivalence»' 'Aleph.«0.4.1.13.5.ResidualDistance»'
```

Temporary Lean checks confirmed the residual zero test, computation of `quotientDescend` on representatives and unique function descent for an image quotient with an independent target universe. The latter used the three unary factor lemmas above. `#print axioms` reported none for `AddHom.map_sub`, `Quot.sound` for `unaryFactor_unique`, and `propext` plus `Quot.sound` for `quotientDescend`, `quotient_class_eq_iff` and the cross-universe check. These checks cover the interfaces. The subgroup bridge, full projection development and integration still await implementation.

The standalone packages pin Lean 4.34.0-rc1. Their earlier builds and censuses at `4ff2c8c5ef9343ca5ea2f6500b9482a901cc1abb` cover unchanged companion trees. They give no build receipt for a new Aleph module. The review used targeted source searches and declaration reads. Local PostgreSQL was unavailable for the atlas packet, so the review makes no exhaustive graph or prose coverage claim.
