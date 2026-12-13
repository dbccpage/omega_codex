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
-/

import AlephMonster.Unit
import AlephMonster.Scalars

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
  zero_add := by
    rintro ⟨a, b⟩
    simp [pairAdd, Rat.zero_add]
  mul_assoc := mulSplit_assoc
  mul_one := mulSplit_mul_one
  one_mul := mulSplit_one_mul
  mul_zero := by
    rintro ⟨a, b⟩
    simp [mulSplit, Rat.mul_zero, Rat.add_zero]
  zero_mul := by
    rintro ⟨a, b⟩
    simp [mulSplit, Rat.zero_mul, Rat.add_zero]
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
  smul_zero_elem := by
    intro s
    simp [pairSmul]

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
  zero_add := by
    rintro ⟨a, b⟩
    simp [pairAdd, Rat.zero_add]
  mul_assoc := mulDual_assoc
  mul_one := mulDual_mul_one
  one_mul := mulDual_one_mul
  mul_zero := by
    rintro ⟨a, b⟩
    simp [mulDual, Rat.mul_zero, Rat.add_zero]
  zero_mul := by
    rintro ⟨a, b⟩
    simp [mulDual, Rat.zero_mul, Rat.add_zero]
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
  smul_zero_elem := by
    intro s
    simp [pairSmul]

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

holds_on Terms: `Scalars.rat_mul_ne_zero` (core `Rat` has no zero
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
    · exact False.elim (Scalars.rat_mul_ne_zero ha ha h1)
  subst ha
  simp only [Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add] at h2
  have hb : b = 0 := by
    by_cases hb : b = 0
    · exact hb
    · exact False.elim (Scalars.rat_mul_ne_zero hb hb h2)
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

end AlephMonster.Rivals
