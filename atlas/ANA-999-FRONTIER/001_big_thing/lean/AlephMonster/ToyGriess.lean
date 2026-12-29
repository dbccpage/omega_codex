/-
ToyGriess.lean — a 3-dimensional toy Griess-shaped algebra (Cycle 3).

The algebra is `G_toy = Rat ⊕ V` where
`V = {(x1, x2, x3) : Rat³ | x1 + x2 + x3 = 0}`, with product

  (r, x) * (s, y) = (r*s + ⟨x, y⟩,  r*y + s*x + x • y),
  ⟨x, y⟩ = x1*y1 + x2*y2 + x3*y3,
  (x • y)_i = x_i * y_i - (1/3) * ⟨x, y⟩.

Carrier choice (documented iso): instead of the subtype
`Rat × {x : Rat × Rat × Rat // x.1 + x.2.1 + x.2.2 = 0}`, the carrier is
the parametrization `Toy = Rat × Rat × Rat`, `(r, x1, x2)`, with the third
`V`-coordinate recovered as `x3 = -x1 - x2` (`thirdCoord`).  The map
`toQuad : Toy → Rat × Rat × Rat × Rat`, `(r, x1, x2) ↦ (r, x1, x2, x3)`,
is injective, its image is exactly the quadruples with
`x1 + x2 + x3 = 0`, and every such quadruple has a preimage
(`toQuad_injective`, `toQuad_sum_zero`, `toQuad_surjective_onto`); that is
the iso with the subtype presentation, stated without importing any
equivalence API.  All proofs are then componentwise exact `Rat`
identities.

holds_on Terms: core `Rat` arithmetic only; `grind` (a Lean-core tactic,
exact rational/linear arithmetic, no floats, no `native_decide`) closes
the component polynomial identities.  The `UnitalAlgebra` instance is
written against the Cycle-3 interface: the fields of Unit.lean *minus*
`mul_assoc` (this algebra is commutative but strictly non-associative, so
it cannot carry the old interface; that is the point of the toy).
Domain/codomain: carrier `Toy = Rat × Rat × Rat` throughout.
Does NOT establish: anything about the actual Griess algebra, the
Monster, Majorana algebras, or dimension 196884.  `G_toy` is a
3-dimensional shadow exhibiting, in miniature, the shape
"commutative + unital + invariant form + non-associative + finite
symmetry group with scalar-line fixed points" — no selection theorem for
any large algebra is claimed or implied.  Distributivity and negation
(which the current `UnitalAlgebra` interface does not price) are proved
as separate theorems (`mulToy_add_left` etc.) so an interface extension
can consume them without rework.
-/

import AlephMonster.Unit
import AlephMonster.Engine

namespace AlephMonster.ToyGriess

open AlephMonster

/-- Carrier: `(r, x1, x2)` with `x3 := -x1 - x2` implicit. -/
abbrev Toy : Type := Rat × Rat × Rat

/-- The recovered third `V`-coordinate. -/
def thirdCoord (a : Toy) : Rat := -a.2.1 - a.2.2

/-- `⟨x, y⟩ = x1*y1 + x2*y2 + x3*y3` on the `V`-parts. -/
def innerV (a b : Toy) : Rat :=
  a.2.1 * b.2.1 + a.2.2 * b.2.2 + thirdCoord a * thirdCoord b

/-- `(x • y)_1 = x1*y1 - (1/3)⟨x, y⟩`. -/
def bullet1 (a b : Toy) : Rat := a.2.1 * b.2.1 - (1 / 3) * innerV a b

/-- `(x • y)_2 = x2*y2 - (1/3)⟨x, y⟩`. -/
def bullet2 (a b : Toy) : Rat := a.2.2 * b.2.2 - (1 / 3) * innerV a b

/-- `(x • y)_3 = x3*y3 - (1/3)⟨x, y⟩` (recovered coordinate; the product
below only stores the first two, and `bullet3_eq` shows consistency). -/
def bullet3 (a b : Toy) : Rat :=
  thirdCoord a * thirdCoord b - (1 / 3) * innerV a b

def zeroToy : Toy := (0, 0, 0)
def oneToy : Toy := (1, 0, 0)

def addToy (a b : Toy) : Toy := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def smulToy (s : Rat) (a : Toy) : Toy := (s * a.1, s * a.2.1, s * a.2.2)

def negToy (a : Toy) : Toy := (-a.1, -a.2.1, -a.2.2)

/-- The toy Griess product `(r,x)*(s,y) = (rs + ⟨x,y⟩, r y + s x + x•y)`. -/
def mulToy (a b : Toy) : Toy :=
  (a.1 * b.1 + innerV a b,
   a.1 * b.2.1 + b.1 * a.2.1 + bullet1 a b,
   a.1 * b.2.2 + b.1 * a.2.2 + bullet2 a b)

/-- Invariant form `⟨(r,x), (s,y)⟩ = r*s + ⟨x, y⟩`. -/
def formToy (a b : Toy) : Rat := a.1 * b.1 + innerV a b

/-! ## The parametrization iso with the subtype presentation -/

/-- `(r, x1, x2) ↦ (r, x1, x2, x3)`, `x3 = -x1 - x2`. -/
def toQuad (a : Toy) : Rat × Rat × Rat × Rat :=
  (a.1, a.2.1, a.2.2, thirdCoord a)

theorem toQuad_sum_zero (a : Toy) :
    (toQuad a).2.1 + (toQuad a).2.2.1 + (toQuad a).2.2.2 = 0 := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [toQuad, thirdCoord]
  grind

theorem toQuad_injective : Function.Injective toQuad := by
  rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩ h
  simp only [toQuad, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  simp [h1, h2, h3]

/-- Every quadruple `(r, x1, x2, x3)` with `x1 + x2 + x3 = 0` is in the
image of `toQuad`: the parametrization loses and adds nothing. -/
theorem toQuad_surjective_onto (q : Rat × Rat × Rat × Rat)
    (h : q.2.1 + q.2.2.1 + q.2.2.2 = 0) :
    ∃ a : Toy, toQuad a = q := by
  obtain ⟨r, x1, x2, x3⟩ := q
  refine ⟨(r, x1, x2), ?_⟩
  simp only [toQuad, thirdCoord, Prod.mk.injEq]
  grind

/-- `x • y` really lands in `V`: its three coordinates sum to zero, and
the third is the recovered coordinate of the first two. -/
theorem bullet_sum_zero (a b : Toy) :
    bullet1 a b + bullet2 a b + bullet3 a b = 0 := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  simp only [bullet1, bullet2, bullet3, innerV, thirdCoord]
  grind

theorem bullet3_eq (a b : Toy) :
    bullet3 a b = -bullet1 a b - bullet2 a b := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  simp only [bullet1, bullet2, bullet3, innerV, thirdCoord]
  grind

/-- The third `V`-coordinate of a product is the one the formula
prescribes: `thirdCoord (a*b) = r*y3 + s*x3 + (x•y)_3`.  So the
parametrized product agrees with the subtype product under `toQuad`. -/
theorem thirdCoord_mulToy (a b : Toy) :
    thirdCoord (mulToy a b) =
      a.1 * thirdCoord b + b.1 * thirdCoord a + bullet3 a b := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  simp only [mulToy, bullet1, bullet2, bullet3, innerV, thirdCoord]
  grind

/-! ## Basic laws -/

theorem mulToy_comm (a b : Toy) : mulToy a b = mulToy b a := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  simp only [Prod.mk.injEq, mulToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem mulToy_one_mul (a : Toy) : mulToy oneToy a = a := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [Prod.mk.injEq, mulToy, oneToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem mulToy_mul_one (a : Toy) : mulToy a oneToy = a := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [Prod.mk.injEq, mulToy, oneToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem mulToy_zero_mul (a : Toy) : mulToy zeroToy a = zeroToy := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [Prod.mk.injEq, mulToy, zeroToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem mulToy_mul_zero (a : Toy) : mulToy a zeroToy = zeroToy := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [Prod.mk.injEq, mulToy, zeroToy, bullet1, bullet2, innerV, thirdCoord]
  grind

/-- Distributivity (not priced by the current interface; proved anyway). -/
theorem mulToy_add_left (a b c : Toy) :
    mulToy a (addToy b c) = addToy (mulToy a b) (mulToy a c) := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  obtain ⟨t, z1, z2⟩ := c
  simp only [Prod.mk.injEq, mulToy, addToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem mulToy_add_right (a b c : Toy) :
    mulToy (addToy a b) c = addToy (mulToy a c) (mulToy b c) := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  obtain ⟨t, z1, z2⟩ := c
  simp only [Prod.mk.injEq, mulToy, addToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem addToy_negToy (a : Toy) : addToy a (negToy a) = zeroToy := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [Prod.mk.injEq, addToy, negToy, zeroToy]
  grind

theorem negToy_addToy (a : Toy) : addToy (negToy a) a = zeroToy := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [Prod.mk.injEq, addToy, negToy, zeroToy]
  grind

/-- The `UnitalAlgebra` instance, against the Cycle-3 interface
(Unit.lean fields minus `mul_assoc`).  Unit is `(1, 0, 0)`, i.e. `(1, 0)`
in `(r, x)` notation. -/
def algToy : UnitalAlgebra Toy where
  zero := zeroToy
  one := oneToy
  add := addToy
  mul := mulToy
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
  mul_one := mulToy_mul_one
  one_mul := mulToy_one_mul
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
    simp only [Prod.mk.injEq, smulToy, mulToy, bullet1, bullet2, innerV, thirdCoord]
    grind
/-- Scalar line of the toy algebra is `{(a, 0, 0)}`, as expected. -/
theorem algToy_scalar_line (a : Rat) :
    algToy.smul a algToy.one = (a, 0, 0) := by
  simp only [Prod.mk.injEq, algToy, smulToy, oneToy]
  grind

/-! ## Strict non-associativity: explicit witness

Witnesses (in `(r, x1, x2)` coordinates, `x3 = -x1-x2`):
`a = (0, 1, 0)` i.e. `x = (1, 0, -1)`;
`b = (0, 1, -1)` i.e. `x = (1, -1, 0)`;
`c = (0, 0, 1)` i.e. `x = (0, 1, -1)`.
Then `(a*b)*c = (0, 0, 2/3)` but `a*(b*c) = (0, -2/3, 0)`. -/

theorem nonassoc_left_value :
    mulToy (mulToy (0, 1, 0) (0, 1, -1)) (0, 0, 1) = (0, 0, 2 / 3) := by
  simp only [Prod.mk.injEq, mulToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem nonassoc_right_value :
    mulToy (0, 1, 0) (mulToy (0, 1, -1) (0, 0, 1)) = (0, -2 / 3, 0) := by
  simp only [Prod.mk.injEq, mulToy, bullet1, bullet2, innerV, thirdCoord]
  grind

/-- `G_toy` is strictly non-associative: associativity fails at the
explicit triple above.  Hence no `mul_assoc` field can be added to
`algToy`; commutativity + unitality + invariant form do not imply
associativity (contrast Rivals.lean, where both rivals are associative).

holds_on Terms: the definitions; exact `Rat` computation.
Does NOT establish: non-associativity of any other algebra, in
particular not of the Griess algebra (which is non-associative for its
own reasons, not imported here). -/
theorem mulToy_not_assoc :
    ¬ ∀ a b c : Toy, mulToy (mulToy a b) c = mulToy a (mulToy b c) := by
  intro h
  have h1 := h (0, 1, 0) (0, 1, -1) (0, 0, 1)
  rw [nonassoc_left_value, nonassoc_right_value] at h1
  have h2 : (0 : Rat) = -2 / 3 := congrArg (fun a : Toy => a.2.1) h1
  grind

/-- Associator-shaped restatement: there exist `a b c` with
`(a*b)*c ≠ a*(b*c)`. -/
theorem exists_nonassoc_triple :
    ∃ a b c : Toy, mulToy (mulToy a b) c ≠ mulToy a (mulToy b c) :=
  ⟨(0, 1, 0), (0, 1, -1), (0, 0, 1), by
    rw [nonassoc_left_value, nonassoc_right_value]
    intro h
    have h2 : (0 : Rat) = -2 / 3 := congrArg (fun a : Toy => a.2.1) h
    grind⟩

/-! ## The invariant form -/

theorem formToy_comm (a b : Toy) : formToy a b = formToy b a := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  simp only [formToy, innerV, thirdCoord]
  grind

/-- Associativity of the form: `⟨a*b, c⟩ = ⟨a, b*c⟩`.  This is the
Frobenius/invariance property a Griess-shaped algebra is expected to
carry; here it is a theorem about the explicit toy product, not an
assumption. -/
theorem formToy_assoc (a b c : Toy) :
    formToy (mulToy a b) c = formToy a (mulToy b c) := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  obtain ⟨t, z1, z2⟩ := c
  simp only [formToy, mulToy, bullet1, bullet2, innerV, thirdCoord]
  grind

theorem formToy_add_left (a b c : Toy) :
    formToy (addToy a b) c = formToy a c + formToy b c := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨s, y1, y2⟩ := b
  obtain ⟨t, z1, z2⟩ := c
  simp only [formToy, addToy, innerV, thirdCoord]
  grind

theorem formToy_smul_left (s : Rat) (a b : Toy) :
    formToy (smulToy s a) b = s * formToy a b := by
  obtain ⟨r, x1, x2⟩ := a
  obtain ⟨t, y1, y2⟩ := b
  simp only [formToy, smulToy, innerV, thirdCoord]
  grind

/-- Nondegeneracy: if `⟨a, b⟩ = 0` for every `b`, then `a = 0`.
(Probed at `b = (1,0,0)`, `(0,1,0)`, `(0,0,1)`.) -/
theorem formToy_nondegenerate (a : Toy)
    (h : ∀ b : Toy, formToy a b = 0) : a = zeroToy := by
  obtain ⟨r, x1, x2⟩ := a
  have h1 := h (1, 0, 0)
  have h2 := h (0, 1, 0)
  have h3 := h (0, 0, 1)
  simp only [formToy, innerV, thirdCoord] at h1 h2 h3
  simp only [zeroToy, Prod.mk.injEq]
  grind

/-- The form detects the scalar coordinate: `⟨a, 1⟩ = r`. -/
theorem formToy_one_right (a : Toy) : formToy a oneToy = a.1 := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [formToy, oneToy, innerV, thirdCoord]
  grind

/-! ## `S₃` action by coordinate permutation

Six explicit maps (labelled, not `Equiv.Perm` — core Lean has no
permutation-group API worth importing for six elements).  Each permutes
the `V`-coordinates `(x1, x2, x3)` and fixes `r`; in parametrized
coordinates the third output coordinate is forced, which is exactly the
content of the formulas below. -/

/-- Identity permutation. -/
def permId (a : Toy) : Toy := a

/-- Swap `x1 ↔ x2`. -/
def permSwap12 (a : Toy) : Toy := (a.1, a.2.2, a.2.1)

/-- Swap `x1 ↔ x3`: new `x1` is old `x3 = -x1-x2`, `x2` unchanged. -/
def permSwap13 (a : Toy) : Toy := (a.1, -a.2.1 - a.2.2, a.2.2)

/-- Swap `x2 ↔ x3`: `x1` unchanged, new `x2` is old `x3`. -/
def permSwap23 (a : Toy) : Toy := (a.1, a.2.1, -a.2.1 - a.2.2)

/-- Cycle `(x1, x2, x3) ↦ (x2, x3, x1)`. -/
def permCycle123 (a : Toy) : Toy := (a.1, a.2.2, -a.2.1 - a.2.2)

/-- Cycle `(x1, x2, x3) ↦ (x3, x1, x2)`. -/
def permCycle132 (a : Toy) : Toy := (a.1, -a.2.1 - a.2.2, a.2.1)

/-- The six labelled permutation maps. -/
def perms : List (Toy → Toy) :=
  [permId, permSwap12, permSwap13, permSwap23, permCycle123, permCycle132]

/-- What "algebra automorphism preserving the form" means here, spelled
out: preserves `mulToy`, `formToy`, `oneToy`, `addToy`, `smulToy`, and
has a two-sided inverse. -/
def IsToyAut (f : Toy → Toy) : Prop :=
  (∀ a b, f (mulToy a b) = mulToy (f a) (f b)) ∧
  (∀ a b, formToy (f a) (f b) = formToy a b) ∧
  f oneToy = oneToy ∧
  (∀ a b, f (addToy a b) = addToy (f a) (f b)) ∧
  (∀ (s : Rat) a, f (smulToy s a) = smulToy s (f a)) ∧
  (∃ g : Toy → Toy, (∀ a, g (f a) = a) ∧ ∀ a, f (g a) = a)

theorem permId_aut : IsToyAut permId := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨permId, ?_, ?_⟩⟩ <;>
    simp [permId, oneToy]

theorem permSwap12_aut : IsToyAut permSwap12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨permSwap12, ?_, ?_⟩⟩
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permSwap12, mulToy, bullet1, bullet2, innerV, thirdCoord]
    grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [permSwap12, formToy, innerV, thirdCoord]
    grind
  · simp only [permSwap12, oneToy]; try grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [permSwap12, addToy]; try grind
  · rintro s ⟨r, x1, x2⟩
    simp only [permSwap12, smulToy]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [permSwap12]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [permSwap12]; try grind

theorem permSwap13_aut : IsToyAut permSwap13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨permSwap13, ?_, ?_⟩⟩
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permSwap13, mulToy, bullet1, bullet2, innerV, thirdCoord]
    grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [permSwap13, formToy, innerV, thirdCoord]
    grind
  · simp only [Prod.mk.injEq, permSwap13, oneToy]; try grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permSwap13, addToy]; try grind
  · rintro s ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permSwap13, smulToy]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permSwap13]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permSwap13]; try grind

theorem permSwap23_aut : IsToyAut permSwap23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨permSwap23, ?_, ?_⟩⟩
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permSwap23, mulToy, bullet1, bullet2, innerV, thirdCoord]
    grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [permSwap23, formToy, innerV, thirdCoord]
    grind
  · simp only [Prod.mk.injEq, permSwap23, oneToy]; try grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permSwap23, addToy]; try grind
  · rintro s ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permSwap23, smulToy]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permSwap23]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permSwap23]; try grind

theorem permCycle123_aut : IsToyAut permCycle123 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨permCycle132, ?_, ?_⟩⟩
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permCycle123, mulToy, bullet1, bullet2, innerV, thirdCoord]
    grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [permCycle123, formToy, innerV, thirdCoord]
    grind
  · simp only [Prod.mk.injEq, permCycle123, oneToy]; try grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permCycle123, addToy]; try grind
  · rintro s ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permCycle123, smulToy]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permCycle123, permCycle132]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permCycle123, permCycle132]; try grind

theorem permCycle132_aut : IsToyAut permCycle132 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨permCycle123, ?_, ?_⟩⟩
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permCycle132, mulToy, bullet1, bullet2, innerV, thirdCoord]
    grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [permCycle132, formToy, innerV, thirdCoord]
    grind
  · simp only [Prod.mk.injEq, permCycle132, oneToy]; try grind
  · rintro ⟨r, x1, x2⟩ ⟨s, y1, y2⟩
    simp only [Prod.mk.injEq, permCycle132, addToy]; try grind
  · rintro s ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permCycle132, smulToy]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permCycle132, permCycle123]; try grind
  · rintro ⟨r, x1, x2⟩
    simp only [Prod.mk.injEq, permCycle132, permCycle123]; try grind

/-- All six permutation maps are algebra automorphisms preserving the
form.  (No claim that these exhaust `Aut(G_toy)`; that would be a
separate, priced classification.) -/
theorem perms_aut (f : Toy → Toy) (hf : f ∈ perms) : IsToyAut f := by
  simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact permId_aut
  · exact permSwap12_aut
  · exact permSwap13_aut
  · exact permSwap23_aut
  · exact permCycle123_aut
  · exact permCycle132_aut

theorem perms_length : perms.length = 6 := rfl

/-! ## The `S₃` action, packaged as a group action

The six labelled maps above are packaged as the action `s3Act`
(`ρ`) of an explicit six-element group type `S3`: an inductive with
six constructors, a multiplication table (`S3.mul`, exposed as `*`),
identity (`S3.one`, exposed as `1`), and inverse (`S3.inv`, exposed
as `⁻¹`). The table is the composition table of the coordinate
permutations: `σ * τ` is "first `τ`, then `σ`", matching
`s3Act_mul : s3Act (σ * τ) a = s3Act σ (s3Act τ a)`.

Exactly what is proved: the group laws for the table
(`S3.mul_assoc`, `S3.one_mul`, `S3.mul_one`, `S3.inv_mul`,
`S3.mul_inv`, all by finite cases), the action laws
(`s3Act_one`, `s3Act_mul`), faithfulness of the action in pointwise
form (`s3Act_injective_pointwise`), and that every `s3Act σ` is a
toy automorphism (`s3Act_aut`).
Does NOT establish: that `S3` (via `s3Act`) exhausts `Aut(G_toy)`
— no classification of the full automorphism group is claimed; see
`fixed_by_all_aut_iff_scalar` for what is known about the full
group's fixed points without a classification. -/

/-- The symmetric group on the three `V`-coordinates, as an explicit
six-constructor inductive. Constructor names match the `perm*`
maps: `swap12` swaps `x1 ↔ x2`, `cycle123` sends
`(x1, x2, x3) ↦ (x2, x3, x1)`, etc. -/
inductive S3 where
  | id
  | swap12
  | swap13
  | swap23
  | cycle123
  | cycle132
deriving DecidableEq

namespace S3

/-- Identity element of `S3`. -/
def one : S3 := .id

/-- Multiplication table of `S3`: `mul σ τ` is the permutation
"first `τ`, then `σ`" (composition order matching `s3Act_mul`). -/
def mul : S3 → S3 → S3
  | .id, τ => τ
  | .swap12, .id => .swap12
  | .swap12, .swap12 => .id
  | .swap12, .swap13 => .cycle123
  | .swap12, .swap23 => .cycle132
  | .swap12, .cycle123 => .swap13
  | .swap12, .cycle132 => .swap23
  | .swap13, .id => .swap13
  | .swap13, .swap12 => .cycle132
  | .swap13, .swap13 => .id
  | .swap13, .swap23 => .cycle123
  | .swap13, .cycle123 => .swap23
  | .swap13, .cycle132 => .swap12
  | .swap23, .id => .swap23
  | .swap23, .swap12 => .cycle123
  | .swap23, .swap13 => .cycle132
  | .swap23, .swap23 => .id
  | .swap23, .cycle123 => .swap12
  | .swap23, .cycle132 => .swap13
  | .cycle123, .id => .cycle123
  | .cycle123, .swap12 => .swap23
  | .cycle123, .swap13 => .swap12
  | .cycle123, .swap23 => .swap13
  | .cycle123, .cycle123 => .cycle132
  | .cycle123, .cycle132 => .id
  | .cycle132, .id => .cycle132
  | .cycle132, .swap12 => .swap13
  | .cycle132, .swap13 => .swap23
  | .cycle132, .swap23 => .swap12
  | .cycle132, .cycle123 => .id
  | .cycle132, .cycle132 => .cycle123

/-- Inverse in `S3`: swaps are self-inverse, the two 3-cycles are
mutually inverse. -/
def inv : S3 → S3
  | .id => .id
  | .swap12 => .swap12
  | .swap13 => .swap13
  | .swap23 => .swap23
  | .cycle123 => .cycle132
  | .cycle132 => .cycle123

instance : Mul S3 := ⟨mul⟩
instance : One S3 := ⟨one⟩
instance : Inv S3 := ⟨inv⟩

/-- All six elements of `S3`, as a list. -/
def all : List S3 :=
  [.id, .swap12, .swap13, .swap23, .cycle123, .cycle132]

theorem all_length : all.length = 6 := rfl

theorem mem_all (σ : S3) : σ ∈ all := by
  cases σ <;> simp [all]

/-- Associativity of the `S3` table, by finite cases (216 cases).

holds_on Terms: the table definition.
Does NOT establish: associativity of `mulToy` (false;
`mulToy_not_assoc`) — this is associativity of the symmetry group,
not of the algebra product. -/
theorem mul_assoc (σ τ υ : S3) : (σ * τ) * υ = σ * (τ * υ) := by
  cases σ <;> cases τ <;> cases υ <;> rfl

theorem one_mul (σ : S3) : (1 : S3) * σ = σ := by
  cases σ <;> rfl

theorem mul_one (σ : S3) : σ * (1 : S3) = σ := by
  cases σ <;> rfl

theorem inv_mul (σ : S3) : σ⁻¹ * σ = 1 := by
  cases σ <;> rfl

theorem mul_inv (σ : S3) : σ * σ⁻¹ = 1 := by
  cases σ <;> rfl

end S3

/-- The action `ρ : S3 → Toy → Toy`: each group element acts by the
corresponding coordinate permutation. -/
def s3Act : S3 → Toy → Toy
  | .id => permId
  | .swap12 => permSwap12
  | .swap13 => permSwap13
  | .swap23 => permSwap23
  | .cycle123 => permCycle123
  | .cycle132 => permCycle132

/-- The identity element acts as the identity, pointwise.

holds_on Terms: the definitions. -/
theorem s3Act_one (a : Toy) : s3Act 1 a = a := rfl

/-- Composition law for the action: `ρ (σ * τ) = ρ σ ∘ ρ τ`,
pointwise. Finite case split (36 pairs) on coordinates; this is
the substantive check that the `S3.mul` table is the composition
table of the six permutation maps, in the stated order.

holds_on Terms: the definitions; exact `Rat` coordinate identities.
Does NOT establish: that these are all the automorphisms. -/
theorem s3Act_mul (σ τ : S3) (a : Toy) :
    s3Act (σ * τ) a = s3Act σ (s3Act τ a) := by
  cases σ <;> cases τ <;> obtain ⟨r, x1, x2⟩ := a <;>
    change s3Act (S3.mul _ _) _ = _ <;>
    simp only [S3.mul, s3Act, permId, permSwap12, permSwap13, permSwap23,
      permCycle123, permCycle132, Prod.mk.injEq] <;> grind

/-- Faithfulness of the action, pointwise form: if `ρ σ` and `ρ τ`
agree on every element then `σ = τ`. (Stated pointwise to avoid
function extensionality.) The single element `(0, 1, 0)`, whose
`V`-coordinates `(1, 0, -1)` are pairwise distinct, already
separates all six actions.

holds_on Terms: the definitions; exact `Rat` computation at the
separating element.
Does NOT establish: faithfulness of any larger group action. -/
theorem s3Act_injective_pointwise {σ τ : S3}
    (h : ∀ a, s3Act σ a = s3Act τ a) : σ = τ := by
  have h0 := h (0, 1, 0)
  cases σ <;> cases τ <;>
    simp only [s3Act, permId, permSwap12, permSwap13, permSwap23,
      permCycle123, permCycle132] at h0 <;>
    grind

/-- Every element of `S3` acts as a toy automorphism (preserving
product, form, unit, addition, scalars, with two-sided inverse):
the image of `ρ` lies in `Aut(G_toy)`.

holds_on Terms: the six `perm*_aut` theorems.
Does NOT establish: surjectivity onto `Aut(G_toy)` (no
classification claimed). -/
theorem s3Act_aut (σ : S3) : IsToyAut (s3Act σ) := by
  cases σ
  · exact permId_aut
  · exact permSwap12_aut
  · exact permSwap13_aut
  · exact permSwap23_aut
  · exact permCycle123_aut
  · exact permCycle132_aut

/-- The action's image is exactly the `perms` list, elementwise:
each `s3Act σ` is a member of `perms`. -/
theorem s3Act_mem_perms (σ : S3) : s3Act σ ∈ perms := by
  cases σ <;> simp [s3Act, perms]

/-! ## Fixed points are exactly the scalar line -/

/-- Fixed by all six permutations iff on the scalar line:
`(∀ f ∈ perms, f a = a) ↔ ∃ r, a = (r, 0, 0)`.  Forward uses only
`permSwap12` (forces `x1 = x2`) and `permSwap13` (forces `x1 = x3`).

holds_on Terms: the definitions.
Does NOT establish: any analogue for a larger algebra. (The
fixed points of the *full* automorphism group are settled
separately in `fixed_by_all_aut_iff_scalar` below: they are the
same scalar line, without classifying the full group.) -/
theorem fixed_by_perms_iff_scalar (a : Toy) :
    (∀ f ∈ perms, f a = a) ↔ ∃ r : Rat, a = (r, 0, 0) := by
  constructor
  · intro h
    obtain ⟨r, x1, x2⟩ := a
    have h12 := h permSwap12 (by simp [perms])
    have h13 := h permSwap13 (by simp [perms])
    simp only [permSwap12, Prod.mk.injEq] at h12
    simp only [permSwap13, Prod.mk.injEq] at h13
    refine ⟨r, ?_⟩
    grind
  · rintro ⟨r, rfl⟩ f hf
    simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq, permId, permSwap12, permSwap13, permSwap23, permCycle123,
        permCycle132] <;> grind

/-- Same statement with the scalar line written as `a • 1`. -/
theorem fixed_by_perms_iff_smul_one (a : Toy) :
    (∀ f ∈ perms, f a = a) ↔ ∃ r : Rat, a = algToy.smul r algToy.one := by
  rw [fixed_by_perms_iff_scalar]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, (algToy_scalar_line r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, algToy_scalar_line r⟩

/-! ## Fixed points of the full automorphism group: `G^Aut = ℚ·1`

No classification of `Aut(G_toy)` is needed (or claimed) to compute
its fixed points: the six permutations already cut the fixed set
down to the scalar line (`fixed_by_perms_iff_scalar`), and every
toy automorphism fixes the scalar line pointwise because
`IsToyAut` prices preservation of `oneToy` and of scalars. -/

/-- Every toy automorphism fixes the scalar line pointwise:
`f (r, 0, 0) = (r, 0, 0)`, since `(r, 0, 0) = r • 1`
(`algToy_scalar_line`) and `IsToyAut f` preserves `oneToy` and
`smulToy`.

holds_on Terms: the `oneToy`- and `smulToy`-preservation clauses of
`IsToyAut f`, plus `algToy_scalar_line`. The product/form/addition/
inverse clauses are not used.
Does NOT establish: that `f` is one of the six permutations. -/
theorem isToyAut_fixed_scalar (f : Toy → Toy) (hf : IsToyAut f)
    (r : Rat) : f (r, 0, 0) = (r, 0, 0) := by
  have hone : f oneToy = oneToy := hf.2.2.1
  have hsmul : ∀ (s : Rat) a, f (smulToy s a) = smulToy s (f a) :=
    hf.2.2.2.2.1
  calc f (r, 0, 0) = f (smulToy r oneToy) := by
        congr 1
        simp only [Prod.mk.injEq, smulToy, oneToy]
        grind
    _ = smulToy r (f oneToy) := hsmul r oneToy
    _ = smulToy r oneToy := by rw [hone]
    _ = (r, 0, 0) := by
        simp only [Prod.mk.injEq, smulToy, oneToy]
        grind

/-- `G^Aut = ℚ·1` for the toy: an element fixed by *every* toy
automorphism is exactly a scalar. Forward: the six permutations
are automorphisms (`perms_aut`), so full-Aut fixed implies
perm-fixed, hence scalar. Backward: every automorphism fixes the
scalar line (`isToyAut_fixed_scalar`).

holds_on Terms: `perms_aut`, `fixed_by_perms_iff_scalar`,
`isToyAut_fixed_scalar`.
Does NOT establish: a classification of `Aut(G_toy)` (in
particular not that `Aut(G_toy)` is the image of `s3Act`), nor any
analogue for a larger algebra. -/
theorem fixed_by_all_aut_iff_scalar (a : Toy) :
    (∀ f, IsToyAut f → f a = a) ↔ ∃ r : Rat, a = (r, 0, 0) := by
  constructor
  · intro h
    apply (fixed_by_perms_iff_scalar a).mp
    intro f hf
    exact h f (perms_aut f hf)
  · rintro ⟨r, rfl⟩ f hf
    exact isToyAut_fixed_scalar f hf r

/-- Same statement with the scalar line written as `r • 1`:
`G^Aut = ℚ·1` in `algToy` notation. -/
theorem fixed_by_all_aut_iff_smul_one (a : Toy) :
    (∀ f, IsToyAut f → f a = a) ↔
      ∃ r : Rat, a = algToy.smul r algToy.one := by
  rw [fixed_by_all_aut_iff_scalar]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, (algToy_scalar_line r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, algToy_scalar_line r⟩

/-- The full automorphism group and the six permutations have the
same fixed points, even though the group itself is not classified
here: enlarging `perms` to all of `Aut(G_toy)` does not shrink the
fixed set below the scalar line.

holds_on Terms: `fixed_by_all_aut_iff_scalar`,
`fixed_by_perms_iff_scalar`. -/
theorem fixed_by_all_aut_iff_fixed_by_perms (a : Toy) :
    (∀ f, IsToyAut f → f a = a) ↔ (∀ f ∈ perms, f a = a) :=
  (fixed_by_all_aut_iff_scalar a).trans
    (fixed_by_perms_iff_scalar a).symm

/-- The scalar line is a subalgebra in the concrete sense: closed under
`addToy`, `mulToy`, `smulToy`, and contains `zeroToy`/`oneToy`. -/
theorem scalar_line_closed :
    (∀ r s : Rat, addToy (r, 0, 0) (s, 0, 0) = (r + s, 0, 0)) ∧
    (∀ r s : Rat, mulToy (r, 0, 0) (s, 0, 0) = (r * s, 0, 0)) ∧
    (∀ r s : Rat, smulToy s (r, 0, 0) = (s * r, 0, 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r s <;>
    simp only [Prod.mk.injEq, addToy, mulToy, smulToy, bullet1, bullet2, innerV,
      thirdCoord] <;> grind

/-- Packaged toy-Griess verdict for citation: commutative, unital,
strictly non-associative, associative nondegenerate form, `S₃`
automorphisms, scalar-line fixed points.

Does NOT establish: selection of, or any property of, an actual Griess
algebra or the Monster; see file header. -/
theorem toy_griess_package :
    (∀ a b, mulToy a b = mulToy b a) ∧
    (∀ a, mulToy oneToy a = a) ∧
    (∀ a, mulToy a oneToy = a) ∧
    (¬ ∀ a b c, mulToy (mulToy a b) c = mulToy a (mulToy b c)) ∧
    (∀ a b c, formToy (mulToy a b) c = formToy a (mulToy b c)) ∧
    (∀ a, (∀ b, formToy a b = 0) → a = zeroToy) ∧
    (∀ f ∈ perms, IsToyAut f) ∧
    (∀ a, (∀ f ∈ perms, f a = a) ↔ ∃ r : Rat, a = (r, 0, 0)) :=
  ⟨mulToy_comm, mulToy_one_mul, mulToy_mul_one, mulToy_not_assoc,
   formToy_assoc, formToy_nondegenerate, perms_aut,
   fixed_by_perms_iff_scalar⟩

/-! ## Engine wiring: the Reynolds projector as Lift ∘ Forget

The poem line "`G^M = ℚ·1`" becomes, in the toy, an exact
Lift ∘ Forget fixed-point theorem. The forget map is not the bare
coordinate projection `a ↦ a.1` but the form-theoretic scalar
extraction `forgetScalar a = ⟨a, 1⟩` (`formToy a oneToy`, which
equals `a.1` by `formToy_one_right`); the lift is
`liftScalar r = (r, 0, 0) = r • 1`. Their composite
`reynoldsProjector = liftScalar ∘ forgetScalar` is the Reynolds
average `(1/6) Σ_{σ ∈ S3} σ(a)` over the six permutations
(`s3Average_eq_reynoldsProjector`), and its fixed-point set is
exactly the `S3`-invariant elements, exactly the full-Aut fixed
elements, exactly `ℚ·1` (`lift_forget_fixed_iff_s3_invariant`,
`lift_forget_fixed_iff_aut_invariant`,
`lift_forget_fixed_iff_scalar`). -/

/-- Lift: `r ↦ (r, 0, 0)`, the scalar line parametrization
(`liftScalar_eq_smul_one`: this is `r • 1`). -/
def liftScalar (r : Rat) : Toy := (r, 0, 0)

/-- Forget: `a ↦ ⟨a, 1⟩`, scalar extraction by the invariant form.
Equals the scalar coordinate `a.1` (`forgetScalar_eq_fst`), but is
defined through the form, not as a bare projection. -/
def forgetScalar (a : Toy) : Rat := formToy a oneToy

/-- The Reynolds projector `Lift ∘ Forget`:
`a ↦ (⟨a, 1⟩, 0, 0)`. -/
def reynoldsProjector (a : Toy) : Toy := liftScalar (forgetScalar a)

/-- The Reynolds average over `S3`, by explicit enumeration of the
six permutations: `(1/6) Σ_σ σ(a)`. -/
def s3Average (a : Toy) : Toy :=
  smulToy (1 / 6)
    (addToy (s3Act .id a)
      (addToy (s3Act .swap12 a)
        (addToy (s3Act .swap13 a)
          (addToy (s3Act .swap23 a)
            (addToy (s3Act .cycle123 a) (s3Act .cycle132 a))))))

/-- Forget through the form is the scalar coordinate:
`⟨a, 1⟩ = a.1` (`formToy_one_right`). -/
theorem forgetScalar_eq_fst (a : Toy) : forgetScalar a = a.1 :=
  formToy_one_right a

/-- Lift lands on the scalar line as `r • 1`. -/
theorem liftScalar_eq_smul_one (r : Rat) :
    liftScalar r = algToy.smul r algToy.one :=
  (algToy_scalar_line r).symm

/-- Section law: `Forget (Lift r) = r`. The lift is a section of
the forget (Engine Tier-1 `SectionRetraction` below); the other
composite is the projector, not the identity.

holds_on Terms: `formToy_one_right`. -/
theorem forgetScalar_liftScalar (r : Rat) :
    forgetScalar (liftScalar r) = r :=
  formToy_one_right (liftScalar r)

/-- Engine instance: `(forgetScalar, liftScalar)` is a
section/retraction pair in the Engine sense.

holds_on Terms: `forgetScalar_liftScalar`.
Does NOT establish: `liftScalar (forgetScalar a) = a` off the
scalar line (false; see `lift_forget_fixed_iff_scalar`). -/
theorem scalar_sectionRetraction :
    Engine.SectionRetraction forgetScalar liftScalar :=
  ⟨forgetScalar_liftScalar⟩

/-- The lift is injective (Engine: a section is injective). -/
theorem liftScalar_injective : Function.Injective liftScalar :=
  Engine.injective_of_section scalar_sectionRetraction

/-- The forget is surjective (Engine: a retraction is surjective). -/
theorem forgetScalar_surjective : Function.Surjective forgetScalar :=
  Engine.surjective_of_retraction scalar_sectionRetraction

/-- The projector in coordinates: `a ↦ (a.1, 0, 0)`. -/
theorem reynoldsProjector_eq (a : Toy) :
    reynoldsProjector a = (a.1, 0, 0) := by
  simp only [reynoldsProjector, liftScalar, forgetScalar_eq_fst]

/-- The Reynolds average is the Lift ∘ Forget projector:
`(1/6) Σ_{σ ∈ S3} σ(a) = (⟨a, 1⟩, 0, 0)`, by explicit enumeration
of the six permutations. The `V`-coordinates average to zero
because each of `x1, x2, x3` occurs twice and `x1 + x2 + x3 = 0`;
the scalar coordinate averages to `r`.

holds_on Terms: the definitions; exact `Rat` coordinate identities.
Does NOT establish: any averaging statement for a larger group or
algebra. -/
theorem s3Average_eq_reynoldsProjector (a : Toy) :
    s3Average a = reynoldsProjector a := by
  obtain ⟨r, x1, x2⟩ := a
  simp only [s3Average, s3Act, permId, permSwap12, permSwap13, permSwap23,
    permCycle123, permCycle132, addToy, smulToy, reynoldsProjector,
    liftScalar, forgetScalar, formToy, oneToy, innerV, thirdCoord,
    Prod.mk.injEq]
  grind

/-- The projector is idempotent: projecting twice is projecting
once (Engine `roundtrip_idempotent` for the section/retraction
pair). -/
theorem reynoldsProjector_idempotent (a : Toy) :
    reynoldsProjector (reynoldsProjector a) = reynoldsProjector a :=
  Engine.roundtrip_idempotent scalar_sectionRetraction a

/-- `S3`-invariant elements are exactly the scalar line:
`(∀ σ, s3Act σ a = a) ↔ ∃ r, a = (r, 0, 0)`.

holds_on Terms: `fixed_by_perms_iff_scalar` and the definitions of
`s3Act`/`perms`. -/
theorem fixed_by_s3Act_iff_scalar (a : Toy) :
    (∀ σ : S3, s3Act σ a = a) ↔ ∃ r : Rat, a = (r, 0, 0) := by
  constructor
  · intro h
    apply (fixed_by_perms_iff_scalar a).mp
    intro f hf
    simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h .id
    · exact h .swap12
    · exact h .swap13
    · exact h .swap23
    · exact h .cycle123
    · exact h .cycle132
  · rintro ⟨r, rfl⟩ σ
    cases σ <;>
      simp only [Prod.mk.injEq, s3Act, permId, permSwap12, permSwap13,
        permSwap23, permCycle123, permCycle132] <;> grind

/-- Round-trip fixed points are exactly the scalar line:
`Lift (Forget a) = a ↔ ∃ r, a = (r, 0, 0)`.

holds_on Terms: `forgetScalar_eq_fst`, `forgetScalar_liftScalar`. -/
theorem lift_forget_fixed_iff_scalar (a : Toy) :
    liftScalar (forgetScalar a) = a ↔ ∃ r : Rat, a = (r, 0, 0) := by
  constructor
  · intro h
    refine ⟨a.1, ?_⟩
    rw [← h]
    simp only [liftScalar, forgetScalar_eq_fst]
  · rintro ⟨r, rfl⟩
    show liftScalar (forgetScalar (liftScalar r)) = liftScalar r
    rw [forgetScalar_liftScalar]

/-- The Lift ∘ Forget fixed-point theorem, `S3` form: the Reynolds
projector fixes `a` iff `a` is `S3`-invariant. This is the toy
form of the poem line "`G^M = ℚ·1`": the invariant part is the
image, and the fixed set, of Lift ∘ Forget.

holds_on Terms: `lift_forget_fixed_iff_scalar`,
`fixed_by_s3Act_iff_scalar`.
Does NOT establish: the corresponding statement for the Monster
or any larger algebra; `M` here is `S3` acting on `G_toy`. -/
theorem lift_forget_fixed_iff_s3_invariant (a : Toy) :
    liftScalar (forgetScalar a) = a ↔ ∀ σ : S3, s3Act σ a = a :=
  (lift_forget_fixed_iff_scalar a).trans
    (fixed_by_s3Act_iff_scalar a).symm

/-- The Lift ∘ Forget fixed-point theorem, full-Aut form: the
Reynolds projector fixes `a` iff every toy automorphism fixes `a`
(`G^Aut = ℚ·1`, `fixed_by_all_aut_iff_scalar`, restated as a
projector fixed-point set).

holds_on Terms: `lift_forget_fixed_iff_scalar`,
`fixed_by_all_aut_iff_scalar`.
Does NOT establish: a classification of `Aut(G_toy)`. -/
theorem lift_forget_fixed_iff_aut_invariant (a : Toy) :
    liftScalar (forgetScalar a) = a ↔
      ∀ f, IsToyAut f → f a = a :=
  (lift_forget_fixed_iff_scalar a).trans
    (fixed_by_all_aut_iff_scalar a).symm

/-- Exact residual characterization for the form-theoretic forget:
`Residual forgetScalar a b ↔ a.1 = b.1 ∧ a ≠ b`. The forget loses
exactly the `V`-coordinates: two elements are residual against
each other iff they share a scalar coordinate but differ.

holds_on Terms: `Engine.Residual` definition, `forgetScalar_eq_fst`.
Does NOT establish: that any particular pair is residual (that is
the witness below). -/
theorem residual_forgetScalar_iff (a b : Toy) :
    Engine.Residual forgetScalar a b ↔ a.1 = b.1 ∧ a ≠ b := by
  show (forgetScalar a = forgetScalar b ∧ a ≠ b) ↔ a.1 = b.1 ∧ a ≠ b
  rw [forgetScalar_eq_fst, forgetScalar_eq_fst]

/-- Engine instance: the round trip either moves `a` inside its own
fiber (residual pair `(a, Lift (Forget a))`) or fixes it
(Engine `roundtrip_residual_or_eq`). By
`lift_forget_fixed_iff_scalar`, the second case is exactly the
scalar line. -/
theorem reynolds_roundtrip_residual_or_eq (a : Toy) :
    Engine.Residual forgetScalar a (liftScalar (forgetScalar a)) ∨
      liftScalar (forgetScalar a) = a :=
  Engine.roundtrip_residual_or_eq scalar_sectionRetraction a

/-- Witnessed residual for `forgetScalar`: two distinct non-scalar
elements over the same scalar coordinate `0`, via
`residual_forgetScalar_iff`.

holds_on Terms: `residual_forgetScalar_iff`; exact `Rat`
computation.
Does NOT establish: any selection of the toy algebra over rivals. -/
theorem forgetScalar_residual_witness :
    Engine.Residual forgetScalar (0, 1, 0) (0, 0, 1) := by
  rw [residual_forgetScalar_iff]
  exact ⟨rfl, by decide⟩

/-- Engine instance (Stage 5 wiring, retained name): the bare
scalar-coordinate forget `Toy → Rat` has a witnessed residual.
This is the coordinate shadow of `forgetScalar_residual_witness`
(`forgetScalar_eq_fst`: the form-theoretic forget *is* the scalar
coordinate), upgraded above to the Reynolds projector
`liftScalar ∘ forgetScalar` with its exact fixed-point and
residual characterizations.
holds_on Terms: `Engine.Residual` definition only.
Does NOT establish: any selection of the toy algebra over rivals. -/
theorem scalarCoord_forget_residual :
    Engine.Residual (fun a : Toy => a.1) (0, 1, 0) (0, 0, 1) :=
  ⟨rfl, by decide⟩

end AlephMonster.ToyGriess
