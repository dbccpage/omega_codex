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

/-! ## Fixed points are exactly the scalar line -/

/-- Fixed by all six permutations iff on the scalar line:
`(∀ f ∈ perms, f a = a) ↔ ∃ r, a = (r, 0, 0)`.  Forward uses only
`permSwap12` (forces `x1 = x2`) and `permSwap13` (forces `x1 = x3`).

holds_on Terms: the definitions.
Does NOT establish: that the fixed subalgebra of the *full*
automorphism group is the scalar line (only these six maps are
considered), nor any analogue for a larger algebra. -/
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

/-- Engine instance (Stage 5 wiring): the scalar-coordinate forget
`Toy → Rat` has a witnessed residual — two distinct non-scalar
elements over the same scalar coordinate.  The invariant forget
(fixed points = scalar line) is `fixed_by_perms_iff_scalar` above.
holds_on Terms: `Engine.Residual` definition only.
Does NOT establish: any selection of the toy algebra over rivals. -/
theorem scalarCoord_forget_residual :
    Engine.Residual (fun a : Toy => a.1) (0, 1, 0) (0, 0, 1) :=
  ⟨rfl, by decide⟩

end AlephMonster.ToyGriess
