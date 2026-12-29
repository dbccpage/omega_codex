# ALEPH-LIFT-FORGET Report — "Lift. Forget." as a Generative Engine

AuthorityEffect: None. Lean 4.35.0, Init/core only, no Mathlib, no
sorry/admit/custom axiom/native_decide/Float (grep-verified; remaining
hits are prose). Exact Int/Rat only. Clean `lake build` exit 0, 13 jobs;
verbatim receipt in `AlephMonster/BUILD_RECEIPT.txt`. 410 theorems
across 13 modules (381 active + 29 retired legacy, all compiled;
count = `^theorem` declarations per module). Audit prints axioms for
every theorem exactly once (410 `#print axioms`). Every claim tagged
PROVED / CONDITIONAL / REFUTED / IMPORTED / OPEN. Canonical copy of
this report lives at the big_thing root; the copy inside
`AlephMonster/` is a pointer banner (deletion is Jeremy's).

## Pass-1 defects repaired (all four, PROVED)

1. **Dead `mul_assoc` killed.** `UnitalAlgebra` has no associativity field;
   `AssocUnitalAlgebra` is the priced extension. Field audit in Unit header:
   every field used in a named theorem; `zero_add`/`mul_zero`/`zero_mul`/
   `smul_zero_elem` are derived theorems, not fields. Scalar line is
   associative and commutative inside a non-associative, non-commutative
   unital algebra (`scalar_line_mul_assoc/comm`), with concrete countermodel
   `nonAssocNonCommAlg` on Rat³ proving ambient assoc/comm are not forced
   and no associative extension shares its operations. The Griess-shaped
   algebra is no longer banned by the interface.
2. **One Engine, fixed orientation.** `LiftForget.lean` absorbed into
   `Engine.lean`; legacy modules retained compiled with retirement
   banners and a declaration-level migration ledger
   (`AlephMonster/MIGRATION_LEDGER.md`) — absorption is mapped, not
   asserted by dropping imports. `forget : Upper → Base`,
   `lift : Base → Upper` everywhere. Three tiers: (i) section/retraction +
   fiber residual (`Residual`, `Factors`, `FiberConstant`,
   `collision_blocks_factors`, `uf_compose_iff`, Residual-to-Refinement);
   (ii) Galois/closure (`GaloisPair`, `ClosureOp`: Forget∘Lift inflationary/
   monotone/idempotent, Lift∘Forget deflationary; equality form priced on
   antisymmetry, preorder form mutual-≤); (iii) universal free lift
   (`FreeLift`, unit η, forced counit, rigidity, unique iso) —
   **corrected in remediation: unrestricted `FreeLift` collapses**
   (η forced bijective); the generative interface is
   `UniversalLift.UniversalExtension` relative to lawful morphisms.
3. **Engine wired everywhere.** Every downstream module imports Engine and
   constructs instances: Genesis (distinction), Unit (Generated closure,
   scalar-line residual), Arithmetic (obstruction→lift per step), EulerCore
   (quadratic lift), ToyGriess (scalar-coordinate residual), Rivals
   (`forgetMul` fiber, `refineForget` separation), Moonshine
   (`forgetToDimSeq`, trace refinement), MetaSynthesis (registry).
4. **Non-vacuous EulerTerm.** exp_zero/exp_add/exp_iPi = −1/−1≠1 over an
   abstract comm ring; Pass-1 Rat-valued form was inconsistent over a
   divisible additive group (documented). Non-vacuity by parity-exponential
   model on Int×Int. Periodicity exp(iPi+iPi)=1, exp iPi≠1, scalar-line
   transport (−1)•1+1=0 in any unital algebra: PROVED. Analytic exp, π, ℂ,
   completeness: OPEN, unpaid Terms, not derived. Header remark (labelled
   unproved): no EulerTerm over QGauss itself, fourth-root obstruction.

## The ladder

| Stage | Base | Upper | Lift | Forget | Price of Admission | Residual lost | Owners |
|---|---|---|---|---|---|---|---|
| 1 Engine/Genesis | Base type | Upper type | section/free lift | projection | distinction witness | fiber collisions | Engine, Genesis |
| 2 Unit | subsets | generated subalgebra | Generated closure | underlying subset | unit in signature | ∅→scalar line | Unit |
| 3 Arithmetic | ℕ | ℤ, then ℚ | Grothendieck, localization | forget inverses | host Int/Rat IMPORTED; quotient constructions OPEN | additive/multiplicative inverse obstruction | Arithmetic |
| 4 EulerCore | ℚ | ℚ[i] | adjoin sqrt(−1) | forget i | EulerTerm for analytic identity OPEN | sign of i; analytic data | EulerCore |
| 5 ToyGriess/Rivals | (one, scalar line) | algebra | adjoin invariants | forgetMul | selection package OPEN | mul in fiber: split/dual, assoc/non-assoc | ToyGriess, Rivals |
| 6 Moonshine | dim sequence | graded G-module | equivariant trace | plain trace | Moonshine package OPEN | Tr_g for g≠1 | Moonshine |
| 7 MetaSynthesis | — | registry | — | — | — | empty-signature generation CONDITIONAL | MetaSynthesis |

Stage highlights, all PROVED unless tagged: NNO universal property forces
induction, s x≠z, s injective — axiom-free, no choice/funext; Option Nat
junk countermodel (induction and recursor fail). Three-way empty split
GeneratedBare ∅=∅, GeneratedZeroSeeded ∅={0}, Generated ∅={a•1}: the unit
was in the price of admission. QGauss field, i²=−1, universal property.
ToyGriess: commutative, strictly non-associative (witness
(0,1,0),(0,1,−1),(0,0,1): left (0,0,2/3) vs right (0,−2/3,0)), associative
nondegenerate form, six S₃ automorphisms, fixed points exactly scalar line
𝒢^S₃ = ℚ·1. Rivals: forgetMul fiber separated by nilpotent + associator
invariants via Engine refinement. Moonshine: Z/2 modules identical dims and
Tr₁, Tr_g at degree 2 = 1 vs −1, refinement strict. 196884=196883+1 sanity
only; no Monster/V♮ claimed.

## Obstacles and resolutions

- `∃!` is not core notation: defined `Engine.ExistsUnique`.
- Galois idempotence as equality needs antisymmetry: priced hypothesis;
  preorder form proved.
- Factoring converse needs section (constructive, axiom-free) or
  default/surjectivity + choice (labelled).
- Pairs-quotient Int and quotient Rat constructions: OPEN unpaid Terms;
  host types verified against universal properties, tagged IMPORTED.
- Classical.choice footprint in many Rat-arithmetic theorems enters through
  core Rat lemma proofs / grind, not constructions; doc wordings say so.
  Axiom-free core: collision_blocks_factors, section factoring, FreeLift
  rigidity, NNO trio, first distinction. [propext, Quot.sound] without
  choice: Grothendieck universal, parity EulerTerm.
- `no_graded_mul_map_one_to_zero` is not a collision corollary; direct
  proof retained, fence documented.
- Empty-signature negative theorem: CONDITIONAL formalized forms only
  (forget-to-Unit no inverse on ≥2 elements; empty carrier no unital
  algebra; closure-from-∅ trichotomy). No general operad generation claimed.
- Full Aut(𝒢_toy) exhaustiveness: OPEN (six maps proved). Griess/Monster
  selection package + identification: OPEN.

## PR #1285 review remediation

**FreeLift collapse (PROVED).** The unrestricted universal property
quantifies over all types and functions, so instantiating at
`f = id` and comparing `id` with `η ∘ r` forces `η ∘ r = id`:
`Engine.FreeLift.freeLift_unit_bijective`,
`forget_twoSided_inverse`, `no_residual_η/forget` (axiom-free).
Recorded as a limitation of that interface, not of free
constructions; the false "surjectivity fails for genuinely free
lifts" documentation is corrected. A lift becomes generative only
relative to declared structure and lawful morphisms.

**Corrected architecture (PROVED instances).** Refinement (same
carrier, finer forget), Extension (adjoining; unit may miss
elements), and Completion (universal extension relative to lawful
morphisms) are separate interfaces in `UniversalLift.lean`.
`UniversalExtension` is the fixed-source adjunction in data form:
`Hom_U(LX,Y) ≅ Hom_B(X,FY)` up to pointwise Eq (no funext),
restrict natural under target morphisms, extend naturality derived.
Not claimed: functor `L` on all objects, varying source, category
laws beyond action on data. Tier table in
`MetaSynthesis.tierTable`; instances referenced in
`completionInstanceRefs` so the registry cannot drift.

**Scalar image vs embedding (PROVED).**
`UnitalAlgebra.scalarLine_injective_iff`: `a ↦ a•1` injective iff
`zero ≠ one`; trivial algebra is the negative control. "Scalar
line" is an image always, an embedding only under nontriviality.

**ToyGriess S₃ and Reynolds projector (PROVED).** `S3` packaged as
explicit 6-element group (assoc/one/inv by finite cases), faithful
action `s3Act` with `ρ(στ)=ρσ∘ρτ`. Fixed points of *all*
automorphisms = scalar line (`fixed_by_all_aut_iff_scalar`), no
Aut classification claimed (exhaustiveness OPEN). Reynolds wiring:
lift `r ↦ (r,0,0)`, forget `a ↦ formToy a oneToy = a.1 =
(1/6)Σ_σ σ(a)` (average equality by enumeration), section law, and
Lift∘Forget fixed points = S₃-invariant = ℚ·1
(`lift_forget_fixed_iff_aut_invariant`) — the poem line
𝒢^M = ℂ1 as an exact fixed-point theorem for the toy, fenced:
M is S₃/Aut of 𝒢_toy, no Monster claim.

**Consolidation (PROVED compiled).** Legacy `LiftForget`,
`RoundTrip`, `Scalars` restored with retirement banners, root
imports them, complete retained estate compiles; declaration-level
map in `AlephMonster/MIGRATION_LEDGER.md` (incl.
`collision_blocks_uf` = `MetaSynthesis.collision_no_unique_inverse`,
fibre-type `Residual` with no Engine successor, old `EulerTerm`
SUPERSEDED). Deleting retired files is Jeremy's change.

## Does Lift drive ascent? Rung by rung

| Rung | Evidence class | Lift verdict |
|---|---|---|
| Genesis distinction | PROVED finite countermodels | Refinement grammar only; witness paid |
| Unit / Generated closure | PROVED Galois instance | Closure lift drives; unit in price of admission |
| NNO | CONSTRUCTED `NatC` + universal (initiality), host Nat identification | Lift drives; adjunction form OPEN (`NNO-ADJUNCTION`) |
| ℤ | CONSTRUCTED `IntPairs` quotient + universal + host Int identification | Lift drives, not wrapping |
| ℚ | CONSTRUCTED `RatPairs` quotient + universal + host Rat identification | Lift drives over host Int base; `Q-BASE-TRANSPORT` OPEN |
| ℚ[i] | CONSTRUCTED `QGauss` + universal | Lift drives over host Rat base; `QGAUSS-BASE-TRANSPORT` OPEN |
| Host Nat/Int/Rat universals | IMPORTED host, universal verified | Wrapping labelled IMPORTED, generation not claimed |
| Euler | CONDITIONAL `EulerTerm`; parity model non-vacuity | Analytic exp/π/ℂ OPEN priced Terms, not generated |
| ToyGriess / Rivals | PROVED refinement + Reynolds projector | Refinement drives selection separation; selection package OPEN |
| Moonshine trace | PROVED refinement miniature | Refinement drives; Moonshine package OPEN |
| Unrestricted FreeLift | REFUTED as generative (collapse) | Bare lift generates nothing |


## Verdict

PROVED, with tiers distinguished: Refinement instantiates genesis
distinction, generated closure, invariant descent to the scalar line
(Reynolds projector), selection refinement, and equivariant trace
refinement; Completion — universal extension relative to lawful
morphisms, with constructed carriers — instantiates NNO initiality,
ℤ group completion, ℚ localization, and ℚ[i] quadratic extension.
The unrestricted FreeLift instantiates nothing generative: it
collapses. The round-trip residual correctly names, at each rung,
the next invariant that must be adjoined, and adjoining it strictly
separates the fiber.

REFUTED (as unconditional claims): that Lift/Forget alone generates the
ladder. At every rung something was paid at the door — a distinction
witness, the unit in the signature, host Int/Rat or their quotient
constructions, a square root of −1, an EulerTerm for the analytic identity,
a selection package for Griess/Monster. Lossy forget with a witnessed
collision admits no unique inverse without a fiber-separating invariant
(PROVED); bare pairs do not generate structure from an empty signature in
the formalized forms (CONDITIONAL).

"Lift. Forget." carries the *grammar* of ascent — closure, obstruction,
refinement, price — as far as this ladder reaches. It does not carry the
*content*: each rung's structure is bought, and the ledger above is the
receipt. That is the thesis surviving contact with the kernel: not a
free derivation of mathematics, but an exact accounting of what each
lift costs and what each forget loses.
