# ALEPH-LIFT-FORGET Report — "Lift. Forget." as a Generative Engine

AuthorityEffect: None. Lean 4.35.0, Init/core only, no Mathlib, no
sorry/admit/custom axiom/native_decide/Float (grep-verified; remaining
hits are prose). Exact Int/Rat only. Clean `lake build` exit 0, 13 jobs;
verbatim receipt in `BUILD_RECEIPT.txt`. 289 theorems across 10 modules;
204 `#print axioms` lines in Audit (90 axiom-free counting build+audit
duplication; per-module profile below). Every claim tagged
PROVED / CONDITIONAL / REFUTED / IMPORTED / OPEN.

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
   `Engine.lean` (742 lines, 41 theorems); `forget : Upper → Base`,
   `lift : Base → Upper` everywhere. Three tiers: (i) section/retraction +
   fiber residual (`Residual`, `Factors`, `FiberConstant`,
   `collision_blocks_factors`, `uf_compose_iff`, Residual-to-Refinement);
   (ii) Galois/closure (`GaloisPair`, `ClosureOp`: Forget∘Lift inflationary/
   monotone/idempotent, Lift∘Forget deflationary; equality form priced on
   antisymmetry, preorder form mutual-≤); (iii) universal free lift
   (`FreeLift`, unit η, forced counit, rigidity, unique iso).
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

## Verdict

PROVED: one Engine interface — residual/factoring, closure, universal
lift — instantiates every rung built here: genesis distinction, generated
closure, arithmetic completion, quadratic extension, invariant descent to
the scalar line, selection refinement, equivariant trace refinement. The
round-trip residual correctly names, at each rung, the next invariant that
must be adjoined, and adjoining it strictly separates the fiber.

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
