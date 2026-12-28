# AUDIT — Does the Aleph estate already contain the claims of ANA-101-CODA-A?

**Commission:** Jeremy, 2026-12-28 01:06 EST. Audit only — nothing modified, nothing staged for absorption.
**Live main:** `4ff48fcc3c063f9f2823e31dca3b6192528e0748` (re-pinned at audit start).
**Sources read in full:** `atlas/ANA-101-CODA-A/paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `lean4/A.lean`, `lean4/Foundations.lean`, `lean4/lakefile.lean`, `lean4/lean-toolchain`, `docs/lean_claim_map.md`; `atlas/ANA-000-ALEPH/paper_claim_ledger.md` (176,597 B, grepped exhaustively); declaration-level reads of the candidate Aleph modules named below.

## Verdict in one line

**No. Zero of CODA-A's substantive claims are contained in the Aleph estate** — not in ANA-000's paper or claim ledger, and not as declarations in `fm/lean/Aleph`. Three claims have genuine Aleph *analogues* (same theorem shape, different definitions and objects); the rest have no Aleph counterpart at all. The gap is structural, not an oversight of filing: CODA-A is classical linear algebra over additive groups, and Aleph has deliberately never built that layer — its "quotient", "residual", and "obstruction" vocabulary denotes report/observer-side objects, not group quotients and endomorphism leftovers.

---

## 1. CODA-A's claim set, exactly as its ledger states it

CODA-A's own setting (paper §1–§2, `lean4/A.lean`): a **bespoke** `Coda.A.AddCommGroup` class (a structure bundling Add/Neg/Sub/Zero with the group axioms as fields — *not* Lean core's `AddCommGroup`), a bespoke `Coda.A.LinearMap` record (an additive homomorphism: `toFun` + `map_add` only; **no scalar action**), `residual C x := x - C x`, and "projection" as a bare hypothesis `∀ y, C (C y) = C y` (A-D2 has **no named Lean declaration**). The package is dependency-free (lakefile has no requires; header: "ordinary Lean 4 kernel only") and pins **Lean 4.34.0-rc1**.

| ID | Statement (abbreviated, exact in source) | CODA-A evidence class | Proof lives at |
|---|---|---|---|
| A-D1 | `residual(C,x) := x - C x`; `x = C x + residual(C,x)` | DEFINITION | `Coda.A.residual`, `Coda.A.decomposition` |
| A-D2 | Projection: endomorphism with `C ∘ C = C` | DEFINITION (hypothesis only) | no declaration; `is_projection` in Python only |
| A-T1 | `residual(C,x) = 0 ↔ C x = x` | LEAN-PROVED | `Coda.A.residual_zero_iff` |
| A-T2 | `C(residual(C,x)) = 0` for idempotent C | LEAN-PROVED | `Coda.A.residual_in_kernel` |
| A-T3 | `residual(C, residual(C,x)) = residual(C,x)` | LEAN-PROVED | `Coda.A.residual_idempotent` |
| A-T4a | `x ∈ im(C) ↔ C x = x` | LEAN-PROVED | `Coda.A.range_fixed_iff` |
| A-T4b | Internal direct-sum splitting `V = im(C) ⊕ ker(C)` (existence + uniqueness) | LEAN-PROVED | `Coda.A.direct_sum_decomposition`, `direct_sum_unique` |
| A-T5 | Intertwining `T∘C = D∘T` ⇒ `T(residual(C,x)) = residual(D, T x)` | LEAN-PROVED | `Coda.A.residual_transport` |
| A-T6 | `x - y ∈ im(C) ↔ residual(C,x) = residual(C,y)`; induced section `s : V/im(C) → V` with `s[x] = residual(C,x)`, `C(s q) = 0` | LEAN-PROVED | `Coda.A.quotient_residual_iff`, `Coda.A.quotient_section` |
| A-T7 | `R ⊆ ker f` ⇒ unique factorization of additive `f` through `V/R` | LEAN-PROVED **for the underlying function on a `Quot`**; **scalar linearity PROSE ONLY** | `Coda.A.quotient_universal`; prose + rational matrix instances |
| A-T8 | `Real₀ = Primitive Difference ∪ Structure` | **DECLARED COMMITMENT — NOT A THEOREM**, retired 2026-09-23 | none |
| A-T9 | For `V=ℚⁿ`, coordinate ℓ¹ norm, `C²=C`, `im(C)=im(d₀)`: quotient distance `Φ₁([x]) > 0 ↔ x - Cx ≠ 0`; declared-image repairs preserve residual and distance; class `[x]`, representative `x-Cx`, and magnitude `min_f ‖x - d₀f‖₁` are three distinct things (running example: `Φ₁ = 1 ≠ 3 = ‖x-Cx‖₁`) | **PROSE PROOF / FINITE CHECKS — no Lean declaration** | paper §5.1 + A-T4/A-T6 + `test_a_t9_retention.py` |
| A-S1 | Residual data are not decision/provenance data | INTERPRETIVE SCOPE FENCE (formal constructor separation locally) | `CodaA.residual_not_auth` in `D01D02Records.lean` |
| COMP-01 | Exact rational linear-algebra procedures | PYTHON-TESTED INSTANCE | `code/coda_a_core.py` |
| COMP-02 | Finite cochain 5-case residual classifier with exact ℓ¹ quotient solving | PYTHON-TESTED INSTANCE | `code/coda_a_core.py`; Lean defines only the label type |

Note the paper's own framing gap: paper line 77 states A-T1–A-T7 over a field `K` with `V,W` as `K`-modules, but the Lean formalization drops scalars entirely (its `LinearMap` is additive only). For A-T1–A-T6 no statement mentions scalars, so the proved form matches; for A-T7 the scalar part of the stated claim is exactly the part left to prose.

---

## 2. Containment, claim by claim

Checked in both directions: (a) ANA-000's paper/ledger — code search over `atlas/ANA-000-ALEPH` returns **0 hits** for `CODA-A`, `A-T1`, and `cokernel`; the full claim ledger (read and grepped) contains **no A-\* rows and no residual-of-projection rows** — its "residual" rows concern erasure residuals, LiftForget residuals, and report residuals, different objects. (b) `fm/lean/Aleph` — declaration-name searches are exact: `residual_zero_iff` and `residual_in_kernel` occur **only** in `atlas/ANA-101-CODA-A` and in a duplicate copy of the same algebra file carried by `atlas/ANA-109-CODA-GTLA`; `IsProjection` has **0 hits** in `fm/lean/Aleph`; `quotient_universal` occurs only in `fm/lean/Math/…` (the Mathlib-shaped tree), never in Aleph.

| Claim | In ANA-000? | In fm/lean/Aleph? | Match quality / nearest Aleph owner |
|---|---|---|---|
| A-D1 residual def | No | No | **MISSING.** Aleph's many `*Residual*` modules (`0.4.4.0.115.ResidualClosure`, `0.1.1.3.0.RatioResidual`, `0.4.1.13.5.ResidualDistance`, …) define report/closure/ratio residuals — namesakes, not `x - C x` over a group. Definitions do not align. |
| A-D2 projection def | No | No | **MISSING.** No idempotent-endomorphism definition anywhere in Aleph (51 `idempotent` hits are report-normal-form/observer contexts). |
| A-T1 | No | No | **MISSING.** No Aleph declaration proves `residual = 0 ↔ fixed` for any endomorphism. |
| A-T2 | No | No | **MISSING.** |
| A-T3 | No | No | **MISSING.** |
| A-T4a | No | No | **MISSING.** Aleph has no image/fixed-set theory for endomorphisms. |
| A-T4b | No | No | **MISSING.** `direct_sum` has 0 hits in `fm/lean/Aleph`. |
| A-T5 | No | No | **MISSING.** No intertwining/transport theorem for maps between groups in Aleph. (Aleph "transport" results are statement-level transports between papers, a different notion.) |
| A-T6 | No | No | **ANALOGUE ONLY.** Aleph owns the *shape* "descent exists iff fiber constancy" for reports (`Aleph.Obstruction.Factors`, `Aleph.Discovery.FiberDescent.factors_iff_fiberConstant`, `realized_fiber_decode_iff`), and CODA-A's own `Foundations.lean` in fact re-defines those same `Factors`/`FiberConstant` notions. But A-T6 is about group cosets `V/im(C)` and a group-valued section; Aleph's owners are about report maps `X → R` and demand factorization. Different definitions, different objects; neither statement implies the other. |
| A-T7 | No | No | **ANALOGUE ONLY — the closest match in the audit.** Aleph's `0.0.2.1.1.ZeroEquivalence` owns `unary_descends_iff` + `unaryFactor_unique` (a map descends to a setoid quotient iff congruent, factor unique) and `0.2.3.1.0.QuotientDescent` owns `factors_iff_class_constant` — the same universal-property shape. But Aleph's quotient is by a difference kernel's zero relation on an arbitrary type, with no group, no subgroup `R ⊆ ker f`, and no additivity or scalar linearity of the factor to state. CODA-A's group instance is **not** a corollary of Aleph's declarations as they stand, and Aleph's are not CODA-A's. |
| A-T8 | No | No | **NOT A CLAIM.** Retired commitment; nothing to contain. (Aleph's `PrimitiveDifference` in `1.1.0.0.11.Difference` is a witnessed-apartness structure — the paper itself notes A-T8's "Primitive Difference" is *not* that.) |
| A-T9 | No | No | **PARTIAL ANALOGUE ONLY.** Aleph owns quotient-distance *instances and discipline*, not this theorem: `0.4.1.9.0.QuotientDistance` proves one scalar PO instance (`Φ = 2` on the two-edge diagonal, bound + attainment); `0.4.1.13.5.ResidualDistance` owns attained-ℓ¹-distance over integer lists (`IsResidualDistance`, attainment by an equal-length list member). Neither states the general ℚⁿ subspace-distance theorem, the `im(C)=im(d₀)` identification, or the representative-vs-minimum separation. And CODA-A itself holds A-T9 only as prose + finite checks. |
| A-S1 | No (as a claim about CODA-A residuals) | No | **ANALOGUE ONLY.** Aleph enforces the same discipline globally (AuthorityEffect: None; residual/decision type separation is its standing law), but no Aleph declaration or ledger row states A-S1 for CODA-A's residual. |
| COMP-01 / COMP-02 | No | No | **MISSING** as estate content: Python procedures living only in ANA-101's `code/`. (Aleph-side computation lives in Rust/Python elsewhere, but not these procedures.) |

**Aggregate: 0 of 13 substantive items contained** (A-D1, A-D2, A-T1–A-T7, A-T9, A-S1, COMP-01, COMP-02). Analogues only: A-T6, A-T7, A-S1; partial analogue: A-T9. A-T8 is not a claim and is excluded from the count.

**Definitional alignment, stated once for all rows:** CODA-A's primitive layer (own `AddCommGroup` class, own additive `LinearMap`, `Quot`-based group quotient) shares **no definitions** with Aleph's primitive layer (witnessed difference, `DiffObs`, report maps, setoid `ResidualQuotient` over a difference kernel). Even where theorem shapes coincide (A-T7), the statements are over different definitions, so nothing transfers without a bridge or a reproof.

---

## 3. Why not — the structural reason

Aleph was built bottom-up from witnessed difference: its quotients are quotients of *reports* by zero-relations of difference kernels, its residuals are what a report or a lift/forget step leaves behind, and its obstruction is a pair of inputs a report cannot separate. CODA-A is the opposite direction of travel: ordinary undergraduate linear algebra — an idempotent endomorphism of an additive group, its kernel/image splitting, the cokernel as residual classes, and a finite rational ℓ¹ distance on the quotient — formalized against a small self-built group class. That group-algebra layer was never built inside Aleph (Aleph touches core `AddCommGroup` only in passing, e.g. the coboundary identity in `WitnessedDifference.Cochain`), so there is no owner for any of A-T1–A-T6 to have landed in, and ANA-000's ledger — which is the estate's own accounting — never recorded them. The secondary blockers are smaller: a toolchain skew (CODA-A pins 4.34.0-rc1, a *release candidate*, against the estate's 4.35.0) and two evidence gaps inside CODA-A itself (A-T9 and A-T7's scalar linearity are prose/finite-check grade, below the kernel-checked standard an Aleph absorption would claim). Nothing in CODA-A depends on Mathlib or Std — its lakefile is dependency-free — so the Mathlib-free law is **not** a blocker.

---

## 4. Can Aleph absorb them? Per-claim feasibility

| Claim | Feasibility | Work required |
|---|---|---|
| A-D1, A-D2, A-T1–A-T6 | **Absorbable with work** (reproof/port) | The proofs are short, elementary, core-only. Two routes: (i) port `Coda.A` wholesale — rejected: it would install a second, bespoke `AddCommGroup` class next to Lean core's, a definitional fork and a duplicate-owner smell; (ii) **reprove against Lean core `AddCommGroup`** with additive maps as a small local record (or core `AddMonoidHom`-shaped structure): statements survive translation verbatim in content (they use only group axioms), proofs replay almost mechanically. Route (ii) is the honest absorption. |
| A-T7 (function part) | **Absorbable with work** | Same port as above (`Quot` construction is already core-only). Must be cross-referenced against `ZeroEquivalence.unary_descends_iff` in the ledger so the estate doesn't present two unconnected universal properties — they are distinct (group quotient vs setoid quotient), and the ledger rows should say so, not merge them. |
| A-T7 (scalar linearity) | **Absorbable only with new formalization** | Requires building the quotient group (and scalar) structure on `V/R` in the new module and proving the factor additive/scalar — or absorbing the claim **fenced** at prose grade, the way ANA-000 already fences PENDING rows (e.g. `ANA000-DK`: "Not compiled this pass"). |
| A-T9 | **Not absorbable as a proof without substantial new formalization** | Needs finite rational ℓ¹ LP attainment mechanized (or a reproof over exact rational machinery), the `im(C)=im(d₀)` identification, and the representative/minimum separation — none of which exists in Aleph (its distance owners are Int-list and single-instance). Options: (a) new formalization project in its own right; (b) absorb as a **ledger row at prose/finite-check evidence class**, honestly labelled, pointing at ANA-101 as owner of record. (b) is available today; (a) is a commission, not a port. |
| A-T8 | **Nothing to absorb** | Retired commitment. At most a historical cross-reference note if Jeremy wants the genealogy recorded. |
| A-S1 | **Absorbable as a fence** | No port needed; a ledger note + the new module's header can carry the fence in Aleph's own AuthorityEffect vocabulary. |
| COMP-01 / COMP-02 | **Not Aleph-Lean content** | Python procedures. They stay as atlas code custody, or a Rust port is a separate commission. They should not be represented as absorbed by a Lean PR. |

No uncontained claim requires breaking an Aleph commitment — **provided** the absorption reproves against core definitions instead of importing CODA-A's bespoke class, and provided A-T9 is not dressed up as proved. What *would* break commitments: importing the `Coda.A` namespace as a second owner (duplicate-owner/shim in effect), or claiming A-T9/A-T7-scalar at LEAN-PROVED grade.

---

## 5. The concrete change list an absorption PR would need (for Jeremy's decision — not executed)

1. **One new `fm/lean/Aleph` module** (next free number in the appropriate series; namespace under a projection-residual name that cannot collide with Aleph's existing report-residual vocabulary — e.g. declarations qualified so `residual` there is visibly the endomorphism leftover, not a `ResidualClosure`-style report residual) containing: core-`AddCommGroup` reproofs of A-D1, A-T1, A-T2, A-T3, A-T4a, A-T4b, A-T5, A-T6, A-T7-function-part. Estimated ~250–350 lines ported from `A.lean`'s 380.
2. **Definitional ruling recorded in the PR**: absorption is by reproof against Lean core `AddCommGroup`; CODA-A's bespoke `Coda.A.AddCommGroup`/`LinearMap` are *not* imported. (If Jeremy instead rules the bespoke class is the estate's chosen group primitive, that is a much larger decision — it would fork every existing core-`AddCommGroup` use in Aleph — and should not be smuggled into this PR.)
3. **Lakefile/series registration** as the module's series requires, and a **full build under the estate toolchain Lean 4.35.0** (CODA-A's evidence is from 4.34.0-rc1 and does not transfer), with a fresh `#print axioms` audit — expected footprint ⊆ {propext, Quot.sound}, no `sorry`, no custom axioms.
4. **ANA-000 ledger rows**: one row per absorbed claim, carrying the CODA-A ID as provenance, the new Aleph owner (module + declaration), evidence class PROVED (4.35.0), and explicit fences: A-T7-scalar fenced as prose unless formalized in the same PR; A-T9 entered, if at all, as a separate row at PROSE/FINITE-CHECK grade owned by ANA-101, **not** by the new module.
5. **Cross-reference rows, not merges**: a note binding the new A-T7 row to `ZeroEquivalence.unary_descends_iff` / `QuotientDescent.factors_iff_class_constant` stating the two universal properties are distinct (group quotient vs difference-kernel setoid quotient).
6. **Disposition of the duplicates**: ANA-101's `lean4/A.lean` remains the paper's companion (custody), with ANA-101's ledger annotated to point at the Aleph owner for the absorbed claims — or retired, Jeremy's call. **ANA-109-CODA-GTLA carries a second copy of the same `A.lean`**; any absorption must disposition that copy too, or the estate ends with the same declarations in three places.
7. **Must NOT happen**: no Mathlib/Std import anywhere in the new module; no forwarding shim from Aleph to the atlas folder (or vice versa); no edit to the canonical Projection Obstruction manuscript; no renaming of CODA-A's claim IDs in the provenance rows; no evidence-class promotion for A-T9 or A-T7-scalar.

---

## 6. What I could not determine (named plainly)

- **ANA-000 `paper.md` prose (482,817 B) was not read end-to-end.** The claim ledger was read and grepped exhaustively and folder-level code search returns 0 for `CODA-A`/`A-T1`/`cokernel`; by the estate's own accounting a claim with no ledger row is not a contained claim. A purely informal prose mention inside the 482 KB paper cannot be ruled out by this audit.
- **No build was run** in this audit (connector census only, per the commission's method): containment is judged at declaration/statement level from source text, and CODA-A's LEAN-PROVED classes are its ledger's, spot-verified against `A.lean`'s actual declarations, not re-kernel-checked under either toolchain.
- **Code-search index limits**: several quoted-phrase searches failed intermittently at the connector; all load-bearing negatives above rest on exact declaration-name searches (`residual_zero_iff`, `residual_in_kernel`, `IsProjection`, `quotient_universal`, `direct_sum`) which returned clean, complete result sets.
