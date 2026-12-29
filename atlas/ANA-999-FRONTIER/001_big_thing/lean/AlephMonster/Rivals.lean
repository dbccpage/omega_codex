/-
Rivals.lean — the selection obstruction in miniature.

Two unital commutative algebras on the *same* carrier `Rat × Rat`
(pairs of rationals; "2-dimensional over `Rat`" is asserted only in
this carrier sense — no dimension theory is imported), with the same
unit `(1, 0)` and the same scalar line `{(a, 0)}`, which are nevertheless
distinguished by an algebra invariant: one has a nonzero nilpotent, the
other has none. Hence carrier + unitality + commutativity + invariant
scalar line do not select an algebra.

holds_on Terms: core `Rat` arithmetic; both structures are verified to
satisfy every `UnitalAlgebra` law from Unit.lean (they in fact satisfy
more, e.g. distributivity, but only the stated Terms are packaged).
Domain/codomain: carrier `Rat × Rat` throughout.
Does NOT establish: anything directly about dimension 196884, a Griess
algebra, or the Monster. The a fortiori reading — if these data do not
select an algebra in dimension 2, dimension + unitality + invariant line
alone cannot select one in dimension 196884 either (e.g. direct sum
with a zero-product space of any dimension gives further rivals) — is a
comment-level consequence for the paper, not a mechanized theorem here;
only the small case is mechanized.

Cycle 3-4 rewire: the rivals are now read through the Engine interface.
`forgetMul` projects an algebra (on a fixed carrier) to
`(one, scalarLine)`, forgetting `mul` (and `add`, and `smul` off the
scalar line).  Split vs dual lie in one fiber of `forgetMul`
(`Engine.Residual`), the nilpotent invariant does not factor through
`forgetMul` (`Engine.collision_blocks_factors`), and the refined forget
`(forgetMul, nilpotentInvariant, associatorVanishes)` separates the
fiber.  A second fiber is added on the toy-Griess carrier: `algToy`
(non-associative) vs `algAssoc3` (associative, split-type in each extra
coordinate), identified by `forgetMul`, separated by
`associatorVanishes`.  The `UnitalAlgebra` instances below are written
against the Cycle-3 interface (Unit.lean fields minus `mul_assoc`);
associativity of the two 2D rivals is retained as the theorems
`mulSplit_assoc`/`mulDual_assoc`, not as a structure field.
-/

import AlephMonster.Unit
import AlephMonster.Arithmetic
import AlephMonster.Engine
import AlephMonster.ToyGriess

namespace AlephMonster.Rivals

open AlephMonster

/-- Componentwise addition on pairs (shared by both rivals). -/
def pairAdd (x y : Rat × Rat) : Rat × Rat := (x.1 + y.1, x.2 + y.2)

/-- Diagonal scalar action on pairs (shared by both rivals). -/
def pairSmul (a : Rat) (x : Rat × Rat) : Rat × Rat := (a * x.1, a * x.2)

/-- Split rival product: `(a,b)(c,d) = (ac, ad + bc + bd)`. This is the
componentwise product transported along `(a,b) ↦ (a, a+b)`, so it has
nontrivial idempotents and no nonzero nilpotents. Unit `(1,0)`,
scalar line first axis. -/
def mulSplit (x y : Rat × Rat) : Rat × Rat :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- Dual-number rival product: `(a,b)(c,d) = (ac, ad + bc)`, i.e.
`Rat[ε]/(ε²)` with `ε = (0,1)`. Unit `(1,0)`, scalar line first axis,
and `ε` is a nonzero nilpotent. -/
def mulDual (x y : Rat × Rat) : Rat × Rat :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-! ## Both products are commutative, associative, unital -/

theorem mulSplit_comm (x y : Rat × Rat) : mulSplit x y = mulSplit y x := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [mulSplit, Prod.mk.injEq]
  constructor
  · exact Rat.mul_comm a c
  · rw [Rat.mul_comm a d, Rat.mul_comm b c, Rat.mul_comm b d]
    ac_rfl

theorem mulDual_comm (x y : Rat × Rat) : mulDual x y = mulDual y x := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [mulDual, Prod.mk.injEq]
  constructor
  · exact Rat.mul_comm a c
  · rw [Rat.mul_comm a d, Rat.mul_comm b c]
    ac_rfl

theorem mulSplit_assoc (x y z : Rat × Rat) :
    mulSplit (mulSplit x y) z = mulSplit x (mulSplit y z) := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y; obtain ⟨e, f⟩ := z
  simp only [mulSplit, Prod.mk.injEq]
  constructor
  · rw [Rat.mul_assoc]
  · simp only [Rat.add_mul, Rat.mul_add, ← Rat.mul_assoc]
    ac_rfl

theorem mulDual_assoc (x y z : Rat × Rat) :
    mulDual (mulDual x y) z = mulDual x (mulDual y z) := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y; obtain ⟨e, f⟩ := z
  simp only [mulDual, Prod.mk.injEq]
  constructor
  · rw [Rat.mul_assoc]
  · simp only [Rat.add_mul, Rat.mul_add, ← Rat.mul_assoc]
    ac_rfl

theorem mulSplit_one_mul (x : Rat × Rat) : mulSplit (1, 0) x = x := by
  obtain ⟨a, b⟩ := x
  simp [mulSplit, Rat.add_zero]

theorem mulSplit_mul_one (x : Rat × Rat) : mulSplit x (1, 0) = x := by
  obtain ⟨a, b⟩ := x
  simp [mulSplit, Rat.add_zero, Rat.zero_add]

theorem mulDual_one_mul (x : Rat × Rat) : mulDual (1, 0) x = x := by
  obtain ⟨a, b⟩ := x
  simp [mulDual, Rat.add_zero]

theorem mulDual_mul_one (x : Rat × Rat) : mulDual x (1, 0) = x := by
  obtain ⟨a, b⟩ := x
  simp [mulDual, Rat.zero_add]

/-- Four-factor interchange in `Rat`, needed for `smul_mul_smul`
(`ac_rfl` does not reorder factors inside monomials). -/
theorem rat_mul_mul_comm_aux (s a t c : Rat) :
    (s * a) * (t * c) = (s * t) * (a * c) := by
  rw [Rat.mul_assoc s a (t * c), ← Rat.mul_assoc a t c, Rat.mul_comm a t,
    Rat.mul_assoc t a c, ← Rat.mul_assoc s t (a * c)]

/-! ## Packaging both rivals as `UnitalAlgebra (Rat × Rat)` -/

/-- Shared additive/scalar fields are verified once per rival below;
the two structures differ only in `mul`. -/
def algSplit : UnitalAlgebra (Rat × Rat) where
  zero := (0, 0)
  one := (1, 0)
  add := pairAdd
  mul := mulSplit
  smul := pairSmul
  add_comm := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp [pairAdd, Rat.add_comm]
  add_assoc := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    simp [pairAdd, Rat.add_assoc]
  add_zero := by
    rintro ⟨a, b⟩
    simp [pairAdd, Rat.add_zero]
  mul_one := mulSplit_mul_one
  one_mul := mulSplit_one_mul
  smul_one := by
    rintro ⟨a, b⟩
    simp [pairSmul]
  smul_add_scalar := by
    rintro s t ⟨a, b⟩
    simp only [pairSmul, pairAdd, Rat.add_mul]
  smul_zero_scalar := by
    rintro ⟨a, b⟩
    simp [pairSmul]
  smul_smul := by
    rintro s t ⟨a, b⟩
    simp only [pairSmul, ← Rat.mul_assoc]
  smul_mul_smul := by
    rintro s t ⟨a, b⟩ ⟨c, d⟩
    simp only [pairSmul, mulSplit, Prod.mk.injEq, Rat.mul_add]
    constructor
    · exact rat_mul_mul_comm_aux s a t c
    · rw [rat_mul_mul_comm_aux s a t d, rat_mul_mul_comm_aux s b t c,
        rat_mul_mul_comm_aux s b t d]
def algDual : UnitalAlgebra (Rat × Rat) where
  zero := (0, 0)
  one := (1, 0)
  add := pairAdd
  mul := mulDual
  smul := pairSmul
  add_comm := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp [pairAdd, Rat.add_comm]
  add_assoc := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    simp [pairAdd, Rat.add_assoc]
  add_zero := by
    rintro ⟨a, b⟩
    simp [pairAdd, Rat.add_zero]
  mul_one := mulDual_mul_one
  one_mul := mulDual_one_mul
  smul_one := by
    rintro ⟨a, b⟩
    simp [pairSmul]
  smul_add_scalar := by
    rintro s t ⟨a, b⟩
    simp only [pairSmul, pairAdd, Rat.add_mul]
  smul_zero_scalar := by
    rintro ⟨a, b⟩
    simp [pairSmul]
  smul_smul := by
    rintro s t ⟨a, b⟩
    simp only [pairSmul, ← Rat.mul_assoc]
  smul_mul_smul := by
    rintro s t ⟨a, b⟩ ⟨c, d⟩
    simp only [pairSmul, mulDual, Prod.mk.injEq, Rat.mul_add]
    constructor
    · exact rat_mul_mul_comm_aux s a t c
    · rw [rat_mul_mul_comm_aux s a t d, rat_mul_mul_comm_aux s b t c]
/-! ## Same unit, same scalar line -/

theorem rivals_same_one : algSplit.one = algDual.one := rfl

theorem rivals_same_scalar_line (a : Rat) :
    algSplit.smul a algSplit.one = (a, 0) ∧
    algDual.smul a algDual.one = (a, 0) := by
  constructor <;> simp [algSplit, algDual, pairSmul]

/-! ## The distinguishing invariant: nilpotents -/

/-- The dual rival has a nonzero nilpotent `ε = (0,1)`, `ε² = 0`. -/
theorem dual_nilpotent :
    ((0, 1) : Rat × Rat) ≠ (0, 0) ∧ mulDual (0, 1) (0, 1) = (0, 0) := by
  constructor
  · decide
  · simp [mulDual, Rat.add_zero]

/-- The split rival has a nontrivial idempotent `e = (0,1)`,
`e² = e`, `e ≠ 0`, `e ≠ 1`. (Same element, opposite behavior.) -/
theorem split_idempotent :
    ((0, 1) : Rat × Rat) ≠ (0, 0) ∧ ((0, 1) : Rat × Rat) ≠ (1, 0) ∧
    mulSplit (0, 1) (0, 1) = (0, 1) := by
  refine ⟨by decide, by decide, ?_⟩
  simp [mulSplit, Rat.add_zero, Rat.zero_add]

/-- The split rival has no nonzero nilpotent: `x² = 0 → x = 0`.

holds_on Terms: `Arithmetic.rat_mul_ne_zero` (core `Rat` has no zero
divisors).
Does NOT establish: absence of zero divisors in general — indeed
`(0,1)` is a zero divisor in both rivals; nilpotence is the sharper
invariant used here. -/
theorem split_no_nonzero_nilpotent (x : Rat × Rat)
    (h : mulSplit x x = (0, 0)) : x = (0, 0) := by
  obtain ⟨a, b⟩ := x
  simp only [mulSplit, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have ha : a = 0 := by
    by_cases ha : a = 0
    · exact ha
    · exact False.elim (Arithmetic.rat_mul_ne_zero ha ha h1)
  subst ha
  simp only [Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add] at h2
  have hb : b = 0 := by
    by_cases hb : b = 0
    · exact hb
    · exact False.elim (Arithmetic.rat_mul_ne_zero hb hb h2)
  subst hb
  rfl

/-- No injective multiplicative zero-preserving map from the dual rival
to the split rival: nilpotence would transport to a nonzero nilpotent
in the split rival, which has none. In particular there is no algebra
isomorphism between the rivals (an isomorphism in either direction
would yield such a map, directly or via its inverse; the inverse step
is comment-level, the transport obstruction is mechanized).

holds_on Terms: `mul_pres`, `zero_pres`, `inj` as hypotheses.
Does NOT establish: non-isomorphism under maps that drop
multiplicativity or injectivity — as bare carriers they are identical. -/
theorem no_injective_mul_map_dual_to_split (φ : Rat × Rat → Rat × Rat)
    (mul_pres : ∀ x y, φ (mulDual x y) = mulSplit (φ x) (φ y))
    (zero_pres : φ (0, 0) = (0, 0))
    (inj : Function.Injective φ) : False := by
  have hnil : mulSplit (φ (0, 1)) (φ (0, 1)) = (0, 0) := by
    rw [← mul_pres, dual_nilpotent.2, zero_pres]
  have hzero : φ (0, 1) = (0, 0) := split_no_nonzero_nilpotent _ hnil
  have : ((0, 1) : Rat × Rat) = (0, 0) := by
    apply inj
    rw [hzero, zero_pres]
  exact dual_nilpotent.1 this

/-- Selection obstruction, packaged for citation: same carrier, same
unit, same scalar line, both commutative — yet no injective
multiplicative zero-preserving map from dual to split. Dimension
(carrier = pairs) + unitality + commutativity + invariant scalar line
do not select an algebra.

holds_on Terms: the verified structures `algSplit`, `algDual`.
Does NOT establish: the analogous statement at dimension 196884 or
for any specific large algebra; see file header for the exact
comment-level a fortiori reading. -/
theorem dimension_unitality_line_do_not_select :
    algSplit.one = algDual.one ∧
    (∀ a : Rat, algSplit.smul a algSplit.one = algDual.smul a algDual.one) ∧
    (∀ x y, mulSplit x y = mulSplit y x) ∧
    (∀ x y, mulDual x y = mulDual y x) ∧
    (∀ φ : Rat × Rat → Rat × Rat,
      (∀ x y, φ (mulDual x y) = mulSplit (φ x) (φ y)) →
      φ (0, 0) = (0, 0) → Function.Injective φ → False) := by
  refine ⟨rfl, fun a => ?_, mulSplit_comm, mulDual_comm,
    fun φ h1 h2 h3 => no_injective_mul_map_dual_to_split φ h1 h2 h3⟩
  rw [(rivals_same_scalar_line a).1, (rivals_same_scalar_line a).2]

/-! ## Engine rewire: `forgetMul`, its fibers, and refined invariants

`forgetMul` is the forgetful projection
`UnitalAlgebra A → MulForgetData A`, `alg ↦ (alg.one, a ↦ a • alg.one)`.
Exactly what it identifies (see `forgetMul_eq_iff`): two algebra
structures **on the same carrier `A`** (the carrier is retained as the
type index, not as data) with the same unit and the same scalar-line
map.  It forgets `mul`, `add`, and `smul` off the scalar line; `zero`
is not stored but is recoverable as `scalarLine 0`
(`forgetMul_zero`), given the `smul_zero_scalar` Term. -/

open AlephMonster.ToyGriess

/-- The data retained by `forgetMul`: unit and scalar line. -/
structure MulForgetData (A : Type) where
  one : A
  scalarLine : Rat → A

/-- Forget everything except `(one, scalarLine)`; in particular forget
`mul`. -/
def forgetMul {A : Type} (alg : UnitalAlgebra A) : MulForgetData A :=
  ⟨alg.one, fun a => alg.smul a alg.one⟩

theorem forgetMul_one {A : Type} (alg : UnitalAlgebra A) :
    (forgetMul alg).one = alg.one := rfl

theorem forgetMul_scalarLine {A : Type} (alg : UnitalAlgebra A) (a : Rat) :
    (forgetMul alg).scalarLine a = alg.smul a alg.one := rfl

/-- `zero` is recoverable from the retained data, via the priced
`smul_zero_scalar` law: forgetting `zero` loses nothing. -/
theorem forgetMul_zero {A : Type} (alg : UnitalAlgebra A) :
    (forgetMul alg).scalarLine 0 = alg.zero :=
  alg.smul_zero_scalar alg.one

/-- Exact fiber description of `forgetMul`. -/
theorem forgetMul_eq_iff {A : Type} (alg alg' : UnitalAlgebra A) :
    forgetMul alg = forgetMul alg' ↔
      alg.one = alg'.one ∧
      ∀ a : Rat, alg.smul a alg.one = alg'.smul a alg'.one := by
  constructor
  · intro h
    refine ⟨congrArg MulForgetData.one h, fun a => ?_⟩
    exact congrFun (congrArg MulForgetData.scalarLine h) a
  · rintro ⟨hone, hline⟩
    show (⟨alg.one, fun a => alg.smul a alg.one⟩ : MulForgetData A) =
      ⟨alg'.one, fun a => alg'.smul a alg'.one⟩
    -- `congr` discharges the `one` component from `hone` in context.
    congr 1
    funext a
    exact hline a

/-- What `forgetMul` retains does factor through it (positive side):
the unit and the scalar line are functions of the forgotten image. -/
theorem one_factors_forgetMul {A : Type} :
    Engine.Factors (forgetMul (A := A)) (fun alg => alg.one) :=
  ⟨MulForgetData.one, fun _ => rfl⟩

theorem scalarLine_factors_forgetMul {A : Type} :
    Engine.Factors (forgetMul (A := A))
      (fun alg => fun a : Rat => alg.smul a alg.one) :=
  ⟨MulForgetData.scalarLine, fun _ => rfl⟩

/-! ### Invariants that refine `forgetMul` -/

/-- Nilpotent invariant: existence of a nonzero square-zero element. -/
def nilpotentInvariant {A : Type} (alg : UnitalAlgebra A) : Prop :=
  ∃ x : A, x ≠ alg.zero ∧ alg.mul x x = alg.zero

/-- Associator invariant: the associator `(x*y)*z - x*(y*z)` vanishes
identically, stated as equality since the interface prices no
subtraction. -/
def associatorVanishes {A : Type} (alg : UnitalAlgebra A) : Prop :=
  ∀ x y z : A, alg.mul (alg.mul x y) z = alg.mul x (alg.mul y z)

/-- Refined forget: `forgetMul` together with both invariants. -/
def forgetRefined {A : Type} (alg : UnitalAlgebra A) :
    MulForgetData A × Prop × Prop :=
  (forgetMul alg, nilpotentInvariant alg, associatorVanishes alg)

/-- The refinement really refines: `forgetMul` factors through
`forgetRefined` (projection), and so do both invariants. -/
theorem forgetMul_factors_forgetRefined {A : Type} :
    Engine.Factors (forgetRefined (A := A)) (forgetMul (A := A)) :=
  ⟨Prod.fst, fun _ => rfl⟩

theorem nilpotent_factors_forgetRefined {A : Type} :
    Engine.Factors (forgetRefined (A := A))
      (nilpotentInvariant (A := A)) :=
  ⟨fun p => p.2.1, fun _ => rfl⟩

theorem associator_factors_forgetRefined {A : Type} :
    Engine.Factors (forgetRefined (A := A))
      (associatorVanishes (A := A)) :=
  ⟨fun p => p.2.2, fun _ => rfl⟩

/-- `forgetRefined` is literally the Engine refinement move applied to
`forgetMul` with the paired invariant datum. -/
theorem forgetRefined_eq_refineForget {A : Type} :
    forgetRefined (A := A) =
      Engine.refineForget (forgetMul (A := A))
        (fun alg => (nilpotentInvariant alg, associatorVanishes alg)) :=
  rfl

/-! ### Fiber 1: split vs dual on `Rat × Rat` -/

theorem forgetMul_split_dual : forgetMul algSplit = forgetMul algDual := by
  rw [forgetMul_eq_iff]
  exact ⟨rivals_same_one, fun a => by
    rw [(rivals_same_scalar_line a).1, (rivals_same_scalar_line a).2]⟩

theorem algSplit_ne_algDual : algSplit ≠ algDual := by
  intro h
  have hmul : mulSplit (0, 1) (0, 1) = mulDual (0, 1) (0, 1) := by
    have := congrArg UnitalAlgebra.mul h
    exact congrFun (congrFun this (0, 1)) (0, 1)
  rw [split_idempotent.2.2, dual_nilpotent.2] at hmul
  exact split_idempotent.1 hmul

/-- Split and dual form a residual pair for `forgetMul`: same forgotten
image, distinct algebras.  The fiber is nontrivial. -/
theorem residual_split_dual :
    Engine.Residual forgetMul algSplit algDual :=
  ⟨forgetMul_split_dual, algSplit_ne_algDual⟩

theorem nilpotentInvariant_dual : nilpotentInvariant algDual :=
  ⟨(0, 1), dual_nilpotent.1, dual_nilpotent.2⟩

theorem not_nilpotentInvariant_split : ¬ nilpotentInvariant algSplit := by
  rintro ⟨x, hx, hmul⟩
  exact hx (split_no_nonzero_nilpotent x hmul)

theorem nilpotentInvariant_split_ne_dual :
    nilpotentInvariant algSplit ≠ nilpotentInvariant algDual := by
  intro h
  apply not_nilpotentInvariant_split
  rw [h]
  exact nilpotentInvariant_dual

/-- The nilpotent invariant does not factor through `forgetMul`: no
function of `(one, scalarLine)` computes it.  This is the Engine
collision theorem applied to the split/dual fiber. -/
theorem not_factors_forgetMul_nilpotent :
    ¬ Engine.Factors (forgetMul (A := Rat × Rat))
      (nilpotentInvariant (A := Rat × Rat)) :=
  Engine.collision_blocks_factors forgetMul_split_dual
    nilpotentInvariant_split_ne_dual

theorem associatorVanishes_split : associatorVanishes algSplit :=
  mulSplit_assoc

theorem associatorVanishes_dual : associatorVanishes algDual :=
  mulDual_assoc

/-- The refined forget separates the split/dual fiber that `forgetMul`
identifies (via the nilpotent component). -/
theorem forgetRefined_separates_split_dual :
    forgetRefined algSplit ≠ forgetRefined algDual := by
  intro h
  exact nilpotentInvariant_split_ne_dual
    (congrArg (fun p : MulForgetData (Rat × Rat) × Prop × Prop => p.2.1) h)

/-- Strict shrinkage at the split/dual collision, in Engine form:
residual before refinement, not residual after. -/
theorem refinement_strict_split_dual :
    Engine.Residual forgetMul algSplit algDual ∧
    ¬ Engine.Residual (forgetRefined (A := Rat × Rat)) algSplit algDual :=
  ⟨residual_split_dual, fun h =>
    forgetRefined_separates_split_dual h.1⟩

/-- Fiber nontriviality, packaged: some fiber of `forgetMul` (on
`Rat × Rat`) contains two algebras whose products differ pointwise. -/
theorem forgetMul_fiber_nontrivial :
    ∃ alg alg' : UnitalAlgebra (Rat × Rat),
      Engine.Residual forgetMul alg alg' ∧
      ∃ x y : Rat × Rat, alg.mul x y ≠ alg'.mul x y :=
  ⟨algSplit, algDual, residual_split_dual, (0, 1), (0, 1), by
    show mulSplit (0, 1) (0, 1) ≠ mulDual (0, 1) (0, 1)
    rw [split_idempotent.2.2, dual_nilpotent.2]
    exact split_idempotent.1⟩

/-! ### Fiber 2: toy Griess vs a 3-dimensional associative rival

The rival lives on the same carrier `Toy = Rat × Rat × Rat`, with the
same `addToy`, `smulToy`, `zeroToy`, `oneToy` as `algToy` — so
`forgetMul` identifies the pair for the strongest possible reason (same
carrier, same unit, same scalar line, in fact same addition and scalar
action) — but with split-type product in each extra coordinate:
`(r, x1, x2) * (s, y1, y2) = (rs, r*y1 + s*x1 + x1*y1, r*y2 + s*x2 + x2*y2)`,
isomorphic to componentwise `Rat³` via `(r, x1, x2) ↦ (r, r+x1, r+x2)`.
It is commutative and associative; `algToy` is commutative and strictly
non-associative.  Note the naive componentwise product on `Rat³` would
*not* serve as the rival: its unit is `(1,1,1)` and its scalar line is
the diagonal, so `forgetMul` would already separate it from `algToy`.
The transported product above is the priced correction. -/

/-- Split-type product on the toy carrier (associative rival). -/
def mulAssoc3 (a b : Toy) : Toy :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.1 * b.2.1,
   a.1 * b.2.2 + a.2.2 * b.1 + a.2.2 * b.2.2)

theorem mulAssoc3_comm (a b : Toy) : mulAssoc3 a b = mulAssoc3 b a := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  simp only [Prod.mk.injEq, mulAssoc3]
  grind

theorem mulAssoc3_assoc (a b c : Toy) :
    mulAssoc3 (mulAssoc3 a b) c = mulAssoc3 a (mulAssoc3 b c) := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  obtain ⟨t, z1, z2⟩ := c
  simp only [Prod.mk.injEq, mulAssoc3]
  grind

/-- The associative rival as a `UnitalAlgebra Toy` (Cycle-3 interface;
associativity is the separate theorem `mulAssoc3_assoc`). -/
def algAssoc3 : UnitalAlgebra Toy where
  zero := zeroToy
  one := oneToy
  add := addToy
  mul := mulAssoc3
  smul := smulToy
  add_comm := by
    rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, addToy]
    grind
  add_assoc := by
    rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩ ⟨t, z1, z2⟩
    simp only [Prod.mk.injEq, addToy]
    grind
  add_zero := by
    rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, addToy, zeroToy]
    grind
  mul_one := by
    rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, mulAssoc3, oneToy]
    grind
  one_mul := by
    rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, mulAssoc3, oneToy]
    grind
  smul_one := by
    rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, smulToy]
    grind
  smul_add_scalar := by
    rintro s t ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, smulToy, addToy]
    grind
  smul_zero_scalar := by
    rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, smulToy, zeroToy]
    grind
  smul_smul := by
    rintro s t ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, smulToy]
    grind
  smul_mul_smul := by
    rintro s t ⟨r, x1, x2⟩ ⟨u, y1, y2⟩
    simp only [Prod.mk.injEq, smulToy, mulAssoc3]
    grind
theorem algAssoc3_scalar_line (a : Rat) :
    algAssoc3.smul a algAssoc3.one = (a, 0, 0) := by
  simp only [Prod.mk.injEq, algAssoc3, smulToy, oneToy]
  grind

theorem forgetMul_toy_assoc3 : forgetMul algToy = forgetMul algAssoc3 := by
  rw [forgetMul_eq_iff]
  exact ⟨rfl, fun a => by
    rw [algToy_scalar_line, algAssoc3_scalar_line]⟩

theorem mulToy_ne_mulAssoc3_at_witness :
    mulToy (0, 1, 0) (0, 1, 0) ≠ mulAssoc3 (0, 1, 0) (0, 1, 0) := by
  intro h
  have h1 := congrArg (fun a : Toy => a.1) h
  simp only [mulToy, mulAssoc3, innerV, thirdCoord] at h1
  grind

theorem algToy_ne_algAssoc3 : algToy ≠ algAssoc3 := by
  intro h
  have hmul : mulToy (0, 1, 0) (0, 1, 0) = mulAssoc3 (0, 1, 0) (0, 1, 0) := by
    have := congrArg UnitalAlgebra.mul h
    exact congrFun (congrFun this (0, 1, 0)) (0, 1, 0)
  exact mulToy_ne_mulAssoc3_at_witness hmul

/-- Toy vs associative rival: a residual pair for `forgetMul` on `Toy`. -/
theorem residual_toy_assoc3 :
    Engine.Residual forgetMul algToy algAssoc3 :=
  ⟨forgetMul_toy_assoc3, algToy_ne_algAssoc3⟩

theorem associatorVanishes_assoc3 : associatorVanishes algAssoc3 :=
  mulAssoc3_assoc

theorem not_associatorVanishes_toy : ¬ associatorVanishes algToy :=
  mulToy_not_assoc

theorem associatorVanishes_toy_ne_assoc3 :
    associatorVanishes algToy ≠ associatorVanishes algAssoc3 := by
  intro h
  apply not_associatorVanishes_toy
  rw [h]
  exact associatorVanishes_assoc3

/-- The associator invariant does not factor through `forgetMul`:
`(carrier, one, scalarLine)` cannot decide associativity.  Engine
collision theorem applied to the toy/assoc3 fiber. -/
theorem not_factors_forgetMul_associator :
    ¬ Engine.Factors (forgetMul (A := Toy))
      (associatorVanishes (A := Toy)) :=
  Engine.collision_blocks_factors forgetMul_toy_assoc3
    associatorVanishes_toy_ne_assoc3

/-- The refined forget separates the toy/assoc3 fiber (via the
associator component). -/
theorem forgetRefined_separates_toy_assoc3 :
    forgetRefined algToy ≠ forgetRefined algAssoc3 := by
  intro h
  exact associatorVanishes_toy_ne_assoc3
    (congrArg (fun p : MulForgetData Toy × Prop × Prop => p.2.2) h)

/-- Strict shrinkage at the toy/assoc3 collision, in Engine form. -/
theorem refinement_strict_toy_assoc3 :
    Engine.Residual forgetMul algToy algAssoc3 ∧
    ¬ Engine.Residual (forgetRefined (A := Toy)) algToy algAssoc3 :=
  ⟨residual_toy_assoc3, fun h =>
    forgetRefined_separates_toy_assoc3 h.1⟩


end AlephMonster.Rivals
