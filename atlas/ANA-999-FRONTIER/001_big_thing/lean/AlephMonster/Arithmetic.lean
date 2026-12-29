/-
Arithmetic.lean — ALEPH-LIFT-FORGET Cycles 1–2: the number tower as
obstruction → lift, each step priced.

The steps: a natural number object is characterized by its pointwise
universal property (recursor + uniqueness), which constructively
forces `s x ≠ z`, injectivity of `s`, and induction; junk models
(`Option Nat`) fail the universal property. `Nat` has no additive
inverses; adjoining them is the Grothendieck step, verified here as
the universal property of the host `Int`. `Int` has no multiplicative
inverse for `2`; adjoining inverses of nonzero integers is
localization, verified as the universal property of the host `Rat`.
Each obstruction is stated in the lower level and its resolution in
the upper level, with Engine residual statements for the inclusions.

holds_on Terms: the structures defined below. Host `Nat`/`Int`/`Rat`
and their core lemmas are IMPORTED (labelled IMPORTED where used):
this file verifies universal properties of the host types, it does
not reconstruct them from pairs/quotients. The pairs-quotient
construction of `Int` and the quotient construction of `Rat` are
unpaid Terms, named here and not claimed.
Domain/codomain: `Nat`, `Int`, `Rat`, abstract additive
monoids/groups and commutative rings as stated.
Does NOT establish: ordered-field structure, completeness, `ℝ`, `ℂ`,
or any analytic content. Exact `Int`/`Rat` only; no floats.
AuthorityEffect: None.
-/

import AlephMonster.Engine
import AlephMonster.UniversalLift

namespace AlephMonster.Arithmetic

open AlephMonster.Engine
open AlephMonster.UniversalLift

/-- Local notation for core `Rat.divInt` (the `/.` notation is not
in Lean core). -/
local infixl:70 " /." => Rat.divInt

/-! ## Minimal algebraic structures (audited fields)

Each structure carries only the laws used downstream; derivable laws
are theorems, not fields. `CommRing` is shared with EulerCore.lean. -/

/-- An additive commutative monoid: the minimum for stating the
Grothendieck step.

holds_on Terms: the fields are the priced Terms.
Does NOT include: negation, multiplication, order. -/
structure AddCommMonoid (M : Type) where
  zero : M
  add : M → M → M
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x

/-- An additive commutative group: a monoid with negation. The
target structure for the Grothendieck universal property.

holds_on Terms: monoid fields plus `neg` and `add_neg_cancel`.
Does NOT include: multiplication or order. -/
structure AddCommGroup (A : Type) extends AddCommMonoid A where
  neg : A → A
  add_neg_cancel : ∀ x, add x (neg x) = zero

namespace AddCommGroup

variable {A : Type} (G : AddCommGroup A)

/-- `zero` is a left unit (derived from commutativity; not a field).

holds_on Terms: `add_comm`, `add_zero`. -/
theorem zero_add (x : A) : G.add G.zero x = x := by
  rw [G.add_comm, G.add_zero]

/-- Negation cancels on the left (derived; not a field).

holds_on Terms: `add_comm`, `add_neg_cancel`. -/
theorem neg_add_cancel (x : A) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg_cancel]

/-- Additive inverses are unique: the residue `-1` is forced, not
chosen, once it exists.

holds_on Terms: group laws.
Does NOT establish: existence of inverses in any weaker structure
(`Nat` has none; see `nat_add_eq_zero`). -/
theorem neg_unique {x y : A} (h : G.add x y = G.zero) : y = G.neg x := by
  calc y = G.add G.zero y := (G.zero_add y).symm
    _ = G.add (G.add (G.neg x) x) y := by rw [G.neg_add_cancel]
    _ = G.add (G.neg x) (G.add x y) := G.add_assoc _ _ _
    _ = G.add (G.neg x) G.zero := by rw [h]
    _ = G.neg x := G.add_zero _

/-- Double negation is the identity (derived).

holds_on Terms: group laws, via `neg_unique`. -/
theorem neg_neg (x : A) : G.neg (G.neg x) = x :=
  (G.neg_unique (G.neg_add_cancel x)).symm

/-- Negation of a sum (derived).

holds_on Terms: group laws, via `neg_unique`. -/
theorem neg_add (x y : A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  apply Eq.symm
  apply G.neg_unique
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add (G.add (G.add x y) (G.neg x)) (G.neg y) :=
        (G.add_assoc _ _ _).symm
    _ = G.add y (G.neg y) := by
        congr 1
        calc G.add (G.add x y) (G.neg x)
            = G.add (G.add y x) (G.neg x) := by rw [G.add_comm x y]
          _ = G.add y (G.add x (G.neg x)) := G.add_assoc _ _ _
          _ = G.add y G.zero := by rw [G.add_neg_cancel]
          _ = y := G.add_zero y
    _ = G.zero := G.add_neg_cancel y

/-- Cancellation of a common summand against its negation:
`(x + y) + (-x) = y` (derived; the workhorse of the Grothendieck
mixed-sign case).

holds_on Terms: group laws. -/
theorem add_add_neg_cancel (x y : A) :
    G.add (G.add x y) (G.neg x) = y := by
  calc G.add (G.add x y) (G.neg x)
      = G.add (G.add y x) (G.neg x) := by rw [G.add_comm x y]
    _ = G.add y (G.add x (G.neg x)) := G.add_assoc _ _ _
    _ = G.add y G.zero := by rw [G.add_neg_cancel]
    _ = y := G.add_zero y

/-- Left cancellation (derived).

holds_on Terms: group laws. -/
theorem add_left_cancel {x y z : A} (h : G.add x y = G.add x z) :
    y = z := by
  calc y = G.add (G.add (G.neg x) x) y := by
        rw [G.neg_add_cancel, G.zero_add]
    _ = G.add (G.neg x) (G.add x y) := G.add_assoc _ _ _
    _ = G.add (G.neg x) (G.add x z) := by rw [h]
    _ = G.add (G.add (G.neg x) x) z := (G.add_assoc _ _ _).symm
    _ = z := by rw [G.neg_add_cancel, G.zero_add]

end AddCommGroup

/-- A commutative ring, minimal fields: additive commutative group
laws (flattened), commutative associative multiplication with unit,
one distributivity law. The other distributivity, `zero_mul`,
`neg_mul`, etc. are derived below, not fields.

holds_on Terms: the fields are the priced Terms.
Does NOT include: order, inverses, nontriviality (`zero ≠ one` is
separate data wherever needed). -/
structure CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one : ∀ x, mul x one = x
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

namespace CommRing

variable {R : Type} (rR : CommRing R)

/-- The additive group part of a commutative ring.

holds_on Terms: the ring fields. -/
def toAddCommGroup : AddCommGroup R where
  zero := rR.zero
  add := rR.add
  add_comm := rR.add_comm
  add_assoc := rR.add_assoc
  add_zero := rR.add_zero
  neg := rR.neg
  add_neg_cancel := rR.add_neg_cancel

theorem zero_add (x : R) : rR.add rR.zero x = x := by
  rw [rR.add_comm, rR.add_zero]

theorem one_mul (x : R) : rR.mul rR.one x = x := by
  rw [rR.mul_comm, rR.mul_one]

/-- Right distributivity, derived from left distributivity and
commutativity (not a field).

holds_on Terms: `add_mul`, `mul_comm`. -/
theorem mul_add (x y z : R) :
    rR.mul x (rR.add y z) = rR.add (rR.mul x y) (rR.mul x z) := by
  rw [rR.mul_comm x (rR.add y z), rR.add_mul, rR.mul_comm y x,
    rR.mul_comm z x]

theorem neg_add_cancel (x : R) : rR.add (rR.neg x) x = rR.zero := by
  rw [rR.add_comm, rR.add_neg_cancel]

/-- Middle-four interchange for addition (derived; rearrangement
workhorse for EulerCore).

holds_on Terms: `add_assoc`, `add_comm`. -/
theorem add_add_add_comm (a b c d : R) :
    rR.add (rR.add a b) (rR.add c d) = rR.add (rR.add a c) (rR.add b d) := by
  rw [← rR.add_assoc (rR.add a b) c d, rR.add_assoc a b c,
    rR.add_comm b c, ← rR.add_assoc a c b, rR.add_assoc (rR.add a c) b d]

/-- Additive inverses in a commutative ring are unique (derived via
the additive group part).

holds_on Terms: ring fields. -/
theorem neg_unique {x y : R} (h : rR.add x y = rR.zero) :
    y = rR.neg x :=
  rR.toAddCommGroup.neg_unique h

theorem neg_neg (x : R) : rR.neg (rR.neg x) = x :=
  rR.toAddCommGroup.neg_neg x

theorem add_left_cancel {x y z : R} (h : rR.add x y = rR.add x z) :
    y = z :=
  rR.toAddCommGroup.add_left_cancel h

/-- `x * 0 = 0` (derived; not a field).

holds_on Terms: distributivity and additive cancellation. -/
theorem mul_zero (x : R) : rR.mul x rR.zero = rR.zero := by
  apply rR.add_left_cancel (x := rR.mul x rR.zero)
  calc rR.add (rR.mul x rR.zero) (rR.mul x rR.zero)
      = rR.mul x (rR.add rR.zero rR.zero) := (rR.mul_add x _ _).symm
    _ = rR.mul x rR.zero := by rw [rR.add_zero]
    _ = rR.add (rR.mul x rR.zero) rR.zero := (rR.add_zero _).symm

theorem zero_mul (x : R) : rR.mul rR.zero x = rR.zero := by
  rw [rR.mul_comm, rR.mul_zero]

/-- `(-x) * y = -(x * y)` (derived; not a field).

holds_on Terms: distributivity, via `neg_unique`. -/
theorem neg_mul (x y : R) : rR.mul (rR.neg x) y = rR.neg (rR.mul x y) := by
  apply rR.neg_unique
  calc rR.add (rR.mul x y) (rR.mul (rR.neg x) y)
      = rR.mul (rR.add x (rR.neg x)) y := (rR.add_mul x _ y).symm
    _ = rR.mul rR.zero y := by rw [rR.add_neg_cancel]
    _ = rR.zero := rR.zero_mul y

theorem mul_neg (x y : R) : rR.mul x (rR.neg y) = rR.neg (rR.mul x y) := by
  rw [rR.mul_comm x (rR.neg y), rR.neg_mul, rR.mul_comm y x]

/-- Middle-four interchange for multiplication (derived; the
rearrangement workhorse for localization and EulerCore).

holds_on Terms: `mul_assoc`, `mul_comm`. -/
theorem mul_mul_mul_comm (a b c d : R) :
    rR.mul (rR.mul a b) (rR.mul c d) = rR.mul (rR.mul a c) (rR.mul b d) := by
  rw [← rR.mul_assoc (rR.mul a b) c d, rR.mul_assoc a b c,
    rR.mul_comm b c, ← rR.mul_assoc a c b, rR.mul_assoc (rR.mul a c) b d]

/-- Cancellation against a unit on the right: if `u * v = 1` and
`x * u = y * u` then `x = y` (derived).

holds_on Terms: ring fields and the unit witness `mul u v = one`.
Does NOT establish: cancellation by non-units (false in general). -/
theorem eq_of_mul_eq_mul_of_unit {x y u v : R}
    (huv : rR.mul u v = rR.one) (h : rR.mul x u = rR.mul y u) :
    x = y := by
  calc x = rR.mul x rR.one := (rR.mul_one x).symm
    _ = rR.mul x (rR.mul u v) := by rw [huv]
    _ = rR.mul (rR.mul x u) v := (rR.mul_assoc x u v).symm
    _ = rR.mul (rR.mul y u) v := by rw [h]
    _ = rR.mul y (rR.mul u v) := rR.mul_assoc y u v
    _ = rR.mul y rR.one := by rw [huv]
    _ = y := rR.mul_one y

/-- Inverses are unique when they exist (derived): the chosen
inverse function in localization is therefore forced pointwise.

holds_on Terms: ring fields.
Does NOT establish: existence of inverses. -/
theorem inv_unique {u v w : R} (hv : rR.mul u v = rR.one)
    (hw : rR.mul u w = rR.one) : v = w := by
  apply rR.eq_of_mul_eq_mul_of_unit (u := u) (v := v) hv
  rw [rR.mul_comm v u, hv, rR.mul_comm w u, hw]

/-- Product of inverses: if `u` and `v` have inverses `u'`, `v'`,
then `mul u' v'` is an inverse of `mul u v` (derived).

holds_on Terms: ring fields and the two inverse witnesses. -/
theorem mul_inv_mul {u v u' v' : R} (hu : rR.mul u u' = rR.one)
    (hv : rR.mul v v' = rR.one) :
    rR.mul (rR.mul u v) (rR.mul u' v') = rR.one := by
  rw [rR.mul_mul_mul_comm, hu, hv, rR.mul_one]

/-- Cross-multiplication criterion for fractions in a commutative
ring: if `u, v` have inverses `u', v'` and `x * v = y * u`, then
`x * u' = y * v'`. This is well-definedness of `x / u = y / v`
without a quotient construction (derived).

holds_on Terms: ring fields and the two inverse witnesses.
Does NOT establish: anything when `u` or `v` is not a unit. -/
theorem div_eq_div_of_cross {x y u v u' v' : R}
    (hu : rR.mul u u' = rR.one) (hv : rR.mul v v' = rR.one)
    (h : rR.mul x v = rR.mul y u) :
    rR.mul x u' = rR.mul y v' := by
  apply rR.eq_of_mul_eq_mul_of_unit (u := rR.mul u v)
    (v := rR.mul u' v') (rR.mul_inv_mul hu hv)
  calc rR.mul (rR.mul x u') (rR.mul u v)
      = rR.mul (rR.mul x u') (rR.mul v u) := by rw [rR.mul_comm u v]
    _ = rR.mul (rR.mul x v) (rR.mul u' u) :=
        rR.mul_mul_mul_comm x u' v u
    _ = rR.mul x v := by rw [rR.mul_comm u' u, hu, rR.mul_one]
    _ = rR.mul y u := h
    _ = rR.mul (rR.mul y u) (rR.mul v' v) := by
        rw [rR.mul_comm v' v, hv, rR.mul_one]
    _ = rR.mul (rR.mul y v') (rR.mul u v) :=
        (rR.mul_mul_mul_comm y v' u v).symm

/-- The product ring: componentwise operations. Used for the
non-vacuous Euler model in EulerCore.lean.

holds_on Terms: both ring structures.
Does NOT establish: that a product of fields is a field (it is not;
zero divisors appear). -/
def prod {S : Type} (rS : CommRing S) : CommRing (R × S) where
  zero := (rR.zero, rS.zero)
  one := (rR.one, rS.one)
  add x y := (rR.add x.1 y.1, rS.add x.2 y.2)
  mul x y := (rR.mul x.1 y.1, rS.mul x.2 y.2)
  neg x := (rR.neg x.1, rS.neg x.2)
  add_comm x y := Prod.ext (rR.add_comm x.1 y.1) (rS.add_comm x.2 y.2)
  add_assoc x y z :=
    Prod.ext (rR.add_assoc x.1 y.1 z.1) (rS.add_assoc x.2 y.2 z.2)
  add_zero x := Prod.ext (rR.add_zero x.1) (rS.add_zero x.2)
  add_neg_cancel x :=
    Prod.ext (rR.add_neg_cancel x.1) (rS.add_neg_cancel x.2)
  mul_comm x y := Prod.ext (rR.mul_comm x.1 y.1) (rS.mul_comm x.2 y.2)
  mul_assoc x y z :=
    Prod.ext (rR.mul_assoc x.1 y.1 z.1) (rS.mul_assoc x.2 y.2 z.2)
  mul_one x := Prod.ext (rR.mul_one x.1) (rS.mul_one x.2)
  add_mul x y z :=
    Prod.ext (rR.add_mul x.1 y.1 z.1) (rS.add_mul x.2 y.2 z.2)

end CommRing

/-- A ring homomorphism: preserves `one`, `add`, `mul`. Preservation
of `zero` and `neg` are derived, not fields.

holds_on Terms: the three preservation fields.
Does NOT include: injectivity/surjectivity. -/
structure RingHom {R S : Type} (rR : CommRing R) (rS : CommRing S) where
  toFun : R → S
  map_one : toFun rR.one = rS.one
  map_add : ∀ x y, toFun (rR.add x y) = rS.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (rR.mul x y) = rS.mul (toFun x) (toFun y)

namespace RingHom

variable {R S : Type} {rR : CommRing R} {rS : CommRing S}
  (φ : RingHom rR rS)

/-- Ring homs preserve `zero` (derived from additivity).

holds_on Terms: `map_add` and additive cancellation in `S`. -/
theorem map_zero : φ.toFun rR.zero = rS.zero := by
  apply rS.add_left_cancel (x := φ.toFun rR.zero)
  calc rS.add (φ.toFun rR.zero) (φ.toFun rR.zero)
      = φ.toFun (rR.add rR.zero rR.zero) := (φ.map_add _ _).symm
    _ = φ.toFun rR.zero := by rw [rR.add_zero]
    _ = rS.add (φ.toFun rR.zero) rS.zero := (rS.add_zero _).symm

/-- Ring homs preserve negation (derived).

holds_on Terms: `map_add`, `map_zero`, uniqueness of inverses. -/
theorem map_neg (x : R) : φ.toFun (rR.neg x) = rS.neg (φ.toFun x) := by
  apply rS.neg_unique
  calc rS.add (φ.toFun x) (φ.toFun (rR.neg x))
      = φ.toFun (rR.add x (rR.neg x)) := (φ.map_add _ _).symm
    _ = φ.toFun rR.zero := by rw [rR.add_neg_cancel]
    _ = rS.zero := φ.map_zero

end RingHom

/-- An additive monoid homomorphism: preserves `zero` and `add`.
The input data for the Grothendieck step.

holds_on Terms: the two preservation fields. -/
structure AddMonoidHom {M A : Type} (mM : AddCommMonoid M)
    (mA : AddCommMonoid A) where
  toFun : M → A
  map_zero : toFun mM.zero = mA.zero
  map_add : ∀ x y, toFun (mM.add x y) = mA.add (toFun x) (toFun y)

/-! ## Host instances (IMPORTED)

The host types `Nat`, `Int`, `Rat` and their core arithmetic lemmas
are imported from Lean core; the instances below package them.
Nothing here reconstructs them. -/

/-- IMPORTED: host `Nat` as an additive commutative monoid. -/
def natMonoid : AddCommMonoid Nat where
  zero := 0
  add := Nat.add
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  add_zero := Nat.add_zero

/-- IMPORTED: host `Int` as an additive commutative group. -/
def intGroup : AddCommGroup Int where
  zero := 0
  add := Int.add
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := fun x => by show x + 0 = x; omega
  neg := Int.neg
  add_neg_cancel := fun x => by show x + -x = 0; omega

/-- IMPORTED: host `Int` as a commutative ring. -/
def commRingInt : CommRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := fun x => by show x + 0 = x; omega
  add_neg_cancel := fun x => by show x + -x = 0; omega
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  mul_one := Int.mul_one
  add_mul := Int.add_mul

/-- IMPORTED: host `Rat` as a commutative ring. -/
def commRingRat : CommRing Rat where
  zero := 0
  one := 1
  add := Rat.add
  mul := Rat.mul
  neg := Rat.neg
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  add_zero := Rat.add_zero
  add_neg_cancel := Rat.add_neg_cancel
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  mul_one := Rat.mul_one
  add_mul := Rat.add_mul

/-- IMPORTED: the inclusion `Nat → Int` is an additive monoid hom
into the additive group of `Int`.

holds_on Terms: core cast lemmas `Int.natCast_add`.
Does NOT establish: surjectivity (false; `-1` is missed, see
`neg_one_not_in_nat_image`). -/
def natCastHom : AddMonoidHom natMonoid intGroup.toAddCommMonoid where
  toFun n := (n : Int)
  map_zero := rfl
  map_add x y := Int.natCast_add x y

/-- IMPORTED: the inclusion `Int → Rat` is a ring hom.

holds_on Terms: core cast lemmas `Rat.intCast_add`,
`Rat.intCast_mul`.
Does NOT establish: surjectivity (false; `1/2` is missed — the
localization step is exactly the repair). -/
def intCastHom : RingHom commRingInt commRingRat where
  toFun n := (n : Rat)
  map_one := by decide
  map_add x y := Rat.intCast_add x y
  map_mul x y := Rat.intCast_mul x y

/-- Projection computation for the host ring instance (definitional;
stated so rewrites can see through the structure). -/
theorem commRingInt_mul (x y : Int) : commRingInt.mul x y = x * y := rfl

theorem commRingInt_add (x y : Int) : commRingInt.add x y = x + y := rfl

theorem commRingInt_one : commRingInt.one = 1 := rfl

theorem commRingRat_mul (x y : Rat) : commRingRat.mul x y = x * y := rfl

theorem commRingRat_add (x y : Rat) : commRingRat.add x y = x + y := rfl

theorem commRingRat_one : commRingRat.one = 1 := rfl

theorem commRingRat_neg (x : Rat) : commRingRat.neg x = -x := rfl

/-! ## The natural number object: pointwise universal property

A natural number object is given by a carrier, zero, successor, and
a recursor with computation rules and *pointwise* uniqueness (no
function extensionality is needed or used). From these alone,
constructively: successor never hits zero, successor is injective,
and induction holds. The host `Nat` is an instance (IMPORTED
carrier; the recursor is defined here by pattern matching). -/

/-- A natural number object (pointwise form): recursor `iter` with
computation rules and pointwise uniqueness.

holds_on Terms: all fields are the priced Terms; in particular
uniqueness is a field, not derived from the computation rules.
Does NOT include: addition, multiplication, order — those are
defined from `iter` or imported with the host instance. -/
structure NNO where
  N : Type
  z : N
  s : N → N
  iter : ∀ {X : Type}, X → (X → X) → N → X
  iter_z : ∀ {X : Type} (x0 : X) (step : X → X), iter x0 step z = x0
  iter_s : ∀ {X : Type} (x0 : X) (step : X → X) (n : N),
    iter x0 step (s n) = step (iter x0 step n)
  iter_unique : ∀ {X : Type} (x0 : X) (step : X → X) (f : N → X),
    f z = x0 → (∀ n, f (s n) = step (f n)) →
    ∀ n, f n = iter x0 step n

namespace NNO

variable (M : NNO)

/-- Induction, derived from the recursor into the subtype of
elements satisfying the motive. Constructive: no choice, no
function extensionality.

holds_on Terms: the NNO fields.
Does NOT establish: strong induction, well-ordering, or any
arithmetic beyond what the motive states. -/
theorem induction (P : M.N → Prop) (hz : P M.z)
    (hs : ∀ n, P n → P (M.s n)) (n : M.N) : P n := by
  let f : M.N → {x // P x} :=
    M.iter ⟨M.z, hz⟩ (fun p => ⟨M.s p.1, hs p.1 p.2⟩)
  have hid : ∀ n, n = M.iter M.z M.s n :=
    M.iter_unique M.z M.s id rfl (fun _ => rfl)
  have hf : ∀ n, (f n).1 = M.iter M.z M.s n := by
    apply M.iter_unique
    · show (f M.z).1 = M.z
      rw [show f M.z = ⟨M.z, hz⟩ from M.iter_z _ _]
    · intro k
      show (f (M.s k)).1 = M.s (f k).1
      rw [show f (M.s k) = ⟨M.s (f k).1, hs (f k).1 (f k).2⟩ from
        M.iter_s _ _ k]
  have hfst : (f n).1 = n := by rw [hf n, ← hid n]
  have hP : P (f n).1 := (f n).2
  rw [hfst] at hP
  exact hP

/-- Successor never hits zero, derived from the universal property
(recursion into `Bool` separates `z` from every successor).
Constructive.

holds_on Terms: the NNO fields.
Does NOT establish: injectivity of successor (next theorem) or
that every element is zero or a successor (that is induction). -/
theorem s_ne_z (n : M.N) : M.s n ≠ M.z := by
  intro h
  let f : M.N → Bool := M.iter false (fun _ => true)
  have h1 : f (M.s n) = true := M.iter_s false (fun _ => true) n
  have h2 : f M.z = false := M.iter_z false (fun _ => true)
  rw [h] at h1
  rw [h2] at h1
  exact Bool.noConfusion h1

/-- Successor is injective, derived via the predecessor-pair
recursion `n ↦ (pred n, n)`. Constructive.

holds_on Terms: the NNO fields (induction derived above).
Does NOT establish: a predecessor function as data on all of `N`
with `pred z` specified — the pair recursion gives one, but its
value at `z` is a convention, not forced. -/
theorem s_injective : Function.Injective M.s := by
  let g : M.N → M.N × M.N :=
    M.iter (M.z, M.z) (fun p => (p.2, M.s p.2))
  have h2 : ∀ n, (g n).2 = n := by
    apply M.induction
    · show (g M.z).2 = M.z
      rw [show g M.z = (M.z, M.z) from M.iter_z _ _]
    · intro k ih
      show (g (M.s k)).2 = M.s k
      rw [show g (M.s k) = ((g k).2, M.s (g k).2) from M.iter_s _ _ k]
      exact congrArg M.s ih
  have h1 : ∀ n, (g (M.s n)).1 = n := by
    intro n
    rw [show g (M.s n) = ((g n).2, M.s (g n).2) from M.iter_s _ _ n]
    exact h2 n
  intro a b hab
  have : (g (M.s a)).1 = (g (M.s b)).1 := by rw [hab]
  rw [h1 a, h1 b] at this
  exact this

/-- Every element is zero or a successor (derived by induction).

holds_on Terms: the NNO fields.
Does NOT establish: uniqueness of the predecessor as data (that
follows from `s_injective` + `s_ne_z`, but is not packaged here). -/
theorem eq_z_or_succ (n : M.N) : n = M.z ∨ ∃ m, n = M.s m := by
  induction n using M.induction with
  | hz => exact Or.inl rfl
  | hs k _ => exact Or.inr ⟨k, rfl⟩

end NNO

/-- The recursor on host `Nat`, defined by pattern matching.

holds_on Terms: none; definition. -/
def natIter {X : Type} (x0 : X) (step : X → X) : Nat → X
  | 0 => x0
  | n + 1 => step (natIter x0 step n)

/-- IMPORTED carrier: host `Nat` is a natural number object. The
uniqueness proof is induction on `Nat`; no choice, no function
extensionality.

holds_on Terms: host `Nat` and its induction principle (IMPORTED).
Does NOT establish: that `Nat` is the *only* NNO, or initiality in
any category-theoretic sense beyond the pointwise statement. -/
def natNNO : NNO where
  N := Nat
  z := 0
  s := Nat.succ
  iter := natIter
  iter_z _ _ := rfl
  iter_s _ _ _ := rfl
  iter_unique x0 step f hz hs n := by
    induction n with
    | zero => exact hz
    | succ k ih =>
      show f (Nat.succ k) = step (natIter x0 step k)
      rw [hs k, ih]

/-! ### Junk countermodel: `Option Nat`

`Option Nat` with `z = some 0`, `s = Option.map Nat.succ` has a junk
element `none` that is neither zero nor a successor of a reachable
element; induction and the recursor both fail. The universal
property is exactly what excludes junk. -/

/-- Junk-model zero. -/
def junkZ : Option Nat := some 0

/-- Junk-model successor: `none` is a fixed point, unreachable from
`junkZ`. -/
def junkS : Option Nat → Option Nat := Option.map Nat.succ

/-- Induction fails for the junk model: `x ≠ none` holds at `junkZ`,
is preserved by `junkS`, and fails at `none`.

holds_on Terms: none; explicit countermodel.
Does NOT establish: failure of the recursor laws separately (next
theorem), or anything about other junk models. -/
theorem junk_induction_fails :
    ¬ ∀ P : Option Nat → Prop, P junkZ →
      (∀ n, P n → P (junkS n)) → ∀ n, P n := by
  intro h
  have hnone := h (fun x => x ≠ none) (by simp [junkZ])
    (fun n hn => by
      cases n with
      | none => exact absurd rfl hn
      | some k => simp [junkS]) none
  exact hnone rfl

/-- No recursor exists for the junk model: the successor computation
rule at `none` would force a `Bool` equal to its own negation. So
`Option Nat` with `junkZ`/`junkS` is not an NNO, however the recursor
is chosen.

holds_on Terms: none; explicit countermodel.
Does NOT establish: that some other `z`/`s` on `Option Nat` could
not form an NNO (it could, by transport from `Nat`; the point is
this pair does not). -/
theorem junk_no_iter :
    ¬ ∃ iter : ∀ {X : Type}, X → (X → X) → Option Nat → X,
      (∀ {X : Type} (x0 : X) (step : X → X), iter x0 step junkZ = x0) ∧
      ∀ {X : Type} (x0 : X) (step : X → X) (n : Option Nat),
        iter x0 step (junkS n) = step (iter x0 step n) := by
  rintro ⟨iter, -, hs⟩
  have h := hs (X := Bool) false (fun b => !b) none
  simp only [junkS, Option.map_none] at h
  cases hv : iter false (fun b => !b) none <;> simp [hv] at h

/-! ## Step 1 obstruction: `Nat` has no additive inverses

The equation `x + 1 = 0` has no solution in `Nat`; more generally a
sum of naturals is zero only trivially. The lift to `Int` repairs
exactly this. -/

/-- A sum of naturals is zero only if both summands are zero: no
nontrivial additive inverses in `Nat`.

holds_on Terms: host `Nat` addition (IMPORTED), by cases.
Does NOT establish: anything about `Int`, where the statement is
false — that failure is the point of the lift. -/
theorem nat_add_eq_zero {a b : Nat} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a with
  | zero => exact ⟨rfl, by simpa using h⟩
  | succ a => simp [Nat.succ_add] at h

/-- The obstruction, stated as an unsolvable equation in `Nat`.

holds_on Terms: `nat_add_eq_zero`.
Does NOT establish: unsolvability in any larger structure. -/
theorem nat_no_add_inv_one : ¬ ∃ x : Nat, x + 1 = 0 := by
  rintro ⟨x, hx⟩
  exact absurd (nat_add_eq_zero hx).2 (by decide)

/-- The resolution in `Int`: `-1` solves `x + 1 = 0`, and `-1` is
not in the image of `Nat → Int`, so the lift genuinely adjoins a
new element. Engine form: the inclusion has empty residual
(`residual_natCast_empty` below) but is not surjective.

holds_on Terms: host `Int` (IMPORTED).
Does NOT establish: that `Int` adjoins *only* what is needed (that
is the universal property, next section). -/
theorem int_add_inv_one : ∃ x : Int, x + 1 = 0 ∧
    ∀ n : Nat, (n : Int) ≠ x :=
  ⟨-1, by omega, fun n hn => by omega⟩

/-- `-1 ≠ 1` in `Int`: the two roots-of-unity values are distinct.
Finite exact check.

holds_on Terms: host `Int` (IMPORTED). -/
theorem int_neg_one_ne_one : (-1 : Int) ≠ 1 := by decide

/-- `(-1) * (-1) = 1` in `Int`. Finite exact check.

holds_on Terms: host `Int` (IMPORTED). -/
theorem int_neg_one_mul_neg_one : (-1 : Int) * (-1) = 1 := by decide

/-- Engine instance: the inclusion `Nat → Int` collapses nothing —
its residual is empty. The lift loses no distinctions; it only
adjoins.

holds_on Terms: core `Int.ofNat_inj` (IMPORTED).
Does NOT establish: surjectivity (false, see `int_add_inv_one`). -/
theorem residual_natCast_empty (a b : Nat) :
    ¬ Residual (fun n : Nat => (n : Int)) a b :=
  fun h => h.2 (Int.ofNat_inj.mp h.1)

/-! ## The Grothendieck step: universal property of `Int`

IMPORTED host `Int` satisfies the Grothendieck universal property:
every additive monoid hom from `Nat` to an additive commutative
group extends uniquely to an additive map from `Int`. This verifies
that host `Int` is the group completion of `Nat`; the pairs-quotient
construction is an unpaid Term (see file header). -/

/-- Grothendieck universal property for host `Int` (IMPORTED):
given an additive commutative group `A` and a monoid hom
`f : Nat → A`, there is a unique additive `g : Int → A` extending
`f` along the inclusion.

holds_on Terms: host `Int` with its sign cases (IMPORTED), the
group laws of `A`, and `f`'s preservation laws. Constructive: `g`
is defined by sign cases; uniqueness is pointwise, so no choice and
no function extensionality.
Does NOT establish: the pairs-quotient construction of `Int`, a
multiplicative universal property (that is localization, below, one
level up), or that `Int` is initial among rings. -/
theorem int_grothendieck_universal {A : Type} (G : AddCommGroup A)
    (f : AddMonoidHom natMonoid G.toAddCommMonoid) :
    ∃ g : Int → A,
      ((∀ x y, g (x + y) = G.add (g x) (g y)) ∧
        ∀ n : Nat, g (n : Int) = f.toFun n) ∧
      ∀ g' : Int → A,
        (∀ x y, g' (x + y) = G.add (g' x) (g' y)) →
        (∀ n : Nat, g' (n : Int) = f.toFun n) →
        ∀ z, g' z = g z := by
  -- The extension, by sign cases.
  let g : Int → A := fun z => match z with
    | Int.ofNat n => f.toFun n
    | Int.negSucc n => G.neg (f.toFun (n + 1))
  have hg_ofNat : ∀ n : Nat, g (Int.ofNat n) = f.toFun n := fun _ => rfl
  have hg_negSucc : ∀ n : Nat, g (Int.negSucc n) =
      G.neg (f.toFun (n + 1)) := fun _ => rfl
  have hf_add : ∀ m n : Nat,
      f.toFun (m + n) = G.add (f.toFun m) (f.toFun n) :=
    fun m n => f.map_add m n
  -- Mixed-sign case: ofNat + negSucc.
  have mixed : ∀ m n : Nat,
      g (Int.ofNat m + Int.negSucc n) =
        G.add (f.toFun m) (G.neg (f.toFun (n + 1))) := by
    intro m n
    by_cases h : n < m
    · obtain ⟨k, hk⟩ : ∃ k, m = n + 1 + k := ⟨m - (n + 1), by omega⟩
      have hsum : Int.ofNat m + Int.negSucc n = Int.ofNat k := by
        rw [hk]
        show (((n + 1 + k : Nat)) : Int) + Int.negSucc n =
          ((k : Nat) : Int)
        rw [Int.natCast_add, Int.natCast_add, Int.natCast_one,
          show Int.negSucc n = -((n : Int) + 1) from rfl]
        omega
      rw [hsum, hg_ofNat, hk, hf_add (n + 1) k,
        G.add_add_neg_cancel]
    · obtain ⟨k, hk⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
      have hsum : Int.ofNat m + Int.negSucc n = Int.negSucc k := by
        rw [hk]
        show ((m : Nat) : Int) + Int.negSucc (m + k) = Int.negSucc k
        rw [show Int.negSucc (m + k) =
            -(((m + k : Nat) : Int) + 1) from rfl,
          show Int.negSucc k = -((k : Int) + 1) from rfl,
          Int.natCast_add]
        omega
      rw [hsum, hg_negSucc, hk]
      have hsplit : f.toFun (m + k + 1) =
          G.add (f.toFun m) (f.toFun (k + 1)) := by
        have : m + k + 1 = m + (k + 1) := by omega
        rw [this, hf_add]
      rw [hsplit, G.neg_add, ← G.add_assoc, G.add_neg_cancel,
        G.zero_add]
  refine ⟨g, ⟨?_, fun n => hg_ofNat n⟩, ?_⟩
  · intro x y
    cases x with
    | ofNat m =>
      cases y with
      | ofNat n =>
        have hsum : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := by
          show ((m : Nat) : Int) + ((n : Nat) : Int) =
            ((m + n : Nat) : Int)
          rw [Int.natCast_add]
        rw [hsum, hg_ofNat, hg_ofNat, hg_ofNat, hf_add]
      | negSucc n =>
        rw [mixed m n, hg_ofNat, hg_negSucc]
    | negSucc m =>
      cases y with
      | ofNat n =>
        rw [Int.add_comm (Int.negSucc m) (Int.ofNat n), mixed n m,
          hg_ofNat, hg_negSucc, G.add_comm]
      | negSucc n =>
        have hsum : Int.negSucc m + Int.negSucc n =
            Int.negSucc (m + n + 1) := rfl
        rw [hsum, hg_negSucc, hg_negSucc, hg_negSucc, ← G.neg_add,
          ← hf_add, show m + n + 1 + 1 = (m + 1) + (n + 1) from by omega]
  · intro g' hg'_add hg'_ext z
    cases z with
    | ofNat n => exact hg'_ext n
    | negSucc n =>
      -- g' (negSucc n) is forced: it cancels f (n+1).
      have hzero : g' 0 = G.zero := by
        have h0 : g' ((0 : Nat) : Int) = f.toFun 0 := hg'_ext 0
        rw [show ((0 : Nat) : Int) = 0 from rfl] at h0
        rw [h0]
        exact f.map_zero
      have hcancel : G.add (g' (Int.negSucc n)) (f.toFun (n + 1)) =
          G.zero := by
        have hsum : Int.negSucc n + ((n + 1 : Nat) : Int) = 0 := by
          rw [Int.natCast_add, Int.natCast_one,
            show Int.negSucc n = -((n : Int) + 1) from rfl]
          omega
        calc G.add (g' (Int.negSucc n)) (f.toFun (n + 1))
            = G.add (g' (Int.negSucc n)) (g' ((n + 1 : Nat) : Int)) := by
              rw [hg'_ext]
          _ = g' (Int.negSucc n + ((n + 1 : Nat) : Int)) :=
              (hg'_add _ _).symm
          _ = g' 0 := by rw [hsum]
          _ = G.zero := hzero
      have : g' (Int.negSucc n) = G.neg (f.toFun (n + 1)) := by
        have h := G.neg_unique (x := f.toFun (n + 1))
          (y := g' (Int.negSucc n)) (by
            rw [G.add_comm]; exact hcancel)
        exact h
      rw [this, hg_negSucc]

/-! ## Step 2 obstruction: `Int` has no inverse for `2`

The equation `2 * x = 1` has no solution in `Int`. The lift to `Rat`
repairs exactly this, for every nonzero integer at once
(localization, below). -/

/-- No integer is a multiplicative inverse of `2`.

holds_on Terms: host `Int` (IMPORTED), by `omega` (parity).
Does NOT establish: unsolvability in `Rat` (false; next theorem). -/
theorem int_no_inv_two : ¬ ∃ x : Int, 2 * x = 1 := by
  rintro ⟨x, hx⟩
  omega

/-- The resolution in `Rat`: `1/2` inverts `2`, and `1/2` is not in
the image of `Int → Rat`, so the lift genuinely adjoins.

holds_on Terms: host `Rat` (IMPORTED); `1/2` is notation for the
exact rational, checked by core `Rat` lemmas (no floats).
Does NOT establish: that `Rat` adjoins only what is needed (that is
the localization universal property below). -/
theorem rat_inv_two : ∃ q : Rat, 2 * q = 1 ∧
    ∀ n : Int, (n : Rat) ≠ q := by
  have hhalf : (2 : Rat) * (1 / 2) = 1 := by
    have h : (1 / 2 : Rat) = (2 : Rat)⁻¹ := by
      rw [Rat.div_def, Rat.one_mul]
    rw [h]
    exact Rat.mul_inv_cancel 2 (by decide)
  refine ⟨1 / 2, hhalf, fun n hn => ?_⟩
  have h2 : (2 : Rat) * (n : Rat) = 1 := by rw [hn]; exact hhalf
  have h3 : ((2 * n : Int) : Rat) = ((1 : Int) : Rat) := by
    rw [Rat.intCast_mul,
      show ((2 : Int) : Rat) = 2 from by decide,
      show ((1 : Int) : Rat) = 1 from by decide]
    exact h2
  have h4 : 2 * n = 1 := Rat.intCast_inj.mp h3
  omega

/-- Engine instance: the inclusion `Int → Rat` collapses nothing —
its residual is empty.

holds_on Terms: core `Rat.intCast_inj` (IMPORTED).
Does NOT establish: surjectivity (false, see `rat_inv_two`). -/
theorem residual_intCast_empty (a b : Int) :
    ¬ Residual (fun n : Int => (n : Rat)) a b :=
  fun h => h.2 (Rat.intCast_inj.mp h.1)

/-! ## Finite residue: `-1`, inverses, zero divisors

The pre-analytic residue that Euler transport later consumes:
`-1 ≠ 1`, `(-1) * (-1) = 1`, uniqueness of inverses, no zero
divisors in `Int` and `Rat`. -/

/-- `-1 ≠ 1` in `Rat`: the two roots-of-unity values are distinct.
Finite exact check; no analysis.

holds_on Terms: host `Rat` (IMPORTED). -/
theorem rat_neg_one_ne_one : (-1 : Rat) ≠ 1 := by decide

/-- `(-1) * (-1) = 1` in `Rat`, from core `Rat` lemmas.

holds_on Terms: host `Rat` (IMPORTED). -/
theorem rat_neg_one_mul_neg_one : (-1 : Rat) * (-1) = 1 := by
  rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]

/-- Additive inverses in `Rat` are unique (instance of
`AddCommGroup.neg_unique` for the host ring).

holds_on Terms: host `Rat` (IMPORTED).
Does NOT establish: existence of inverses in any other structure. -/
theorem rat_add_inv_unique {a b c : Rat} (hb : a + b = 0)
    (hc : a + c = 0) : b = c := by
  have h1 : b = -a :=
    commRingRat.toAddCommGroup.neg_unique hb
  have h2 : c = -a :=
    commRingRat.toAddCommGroup.neg_unique hc
  rw [h1, h2]

/-- `Int` has no zero divisors.

holds_on Terms: host `Int` (IMPORTED), via `Int.natAbs_mul`.
Does NOT establish: anything about zero divisors in a general ring
(they exist; cf. Rivals). -/
theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  have h1 : a.natAbs * b.natAbs = 0 := by
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_mul] at this
  cases Nat.mul_eq_zero.mp h1 with
  | inl ha => exact Or.inl (Int.natAbs_eq_zero.mp ha)
  | inr hb => exact Or.inr (Int.natAbs_eq_zero.mp hb)

/-- `Rat` has no zero divisors (derived from core inverse lemmas).

holds_on Terms: core `Rat.inv_mul_cancel` (IMPORTED).
Does NOT establish: anything about zero divisors in a general
algebra. -/
theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro h
  apply hb
  have h1 : a⁻¹ * (a * b) = 0 := by rw [h, Rat.mul_zero]
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h1
  exact h1

/-- Multiplicative inverses in `Rat` are unique when they exist.

holds_on Terms: host `Rat` (IMPORTED), via
`CommRing.inv_unique`.
Does NOT establish: existence (that is `Rat.inv_mul_cancel`, core). -/
theorem rat_mul_inv_unique {a b c : Rat} (hb : a * b = 1)
    (hc : a * c = 1) : b = c :=
  commRingRat.inv_unique hb hc

/-- `Rat` has no square root of `-1`: squares are nonnegative.
This is the step-3 obstruction; its resolution is `QGauss` in
EulerCore.lean.

holds_on Terms: host `Rat` order lemmas `Rat.mul_nonneg`,
`Rat.nonneg_total` (IMPORTED).
Does NOT establish: anything about square roots of positive
rationals, or about `ℂ`. -/
theorem rat_no_sqrt_neg_one (q : Rat) : q * q ≠ -1 := by
  intro h
  have h1 : (0 : Rat) ≤ q * q := by
    rcases Rat.nonneg_total q with hq | hq
    · exact Rat.mul_nonneg hq hq
    · have he : q * q = (-q) * (-q) := by
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rw [he]
      exact Rat.mul_nonneg hq hq
  rw [h] at h1
  exact absurd h1 (by decide)

/-! ## Localization: universal property of `Rat`

IMPORTED host `Rat` is the localization of `Int` at the nonzero
integers: a ring hom out of `Int` that inverts every nonzero integer
extends uniquely to `Rat`. Two forms: with chosen inverses as data
(constructive), and with mere existence of inverses (classical
choice, labelled). The quotient-of-pairs construction of `Rat` is an
unpaid Term (see file header). -/

/-- Localization universal property for host `Rat` (IMPORTED),
data form: given a commutative ring `R`, a ring hom `φ : Int → R`,
and a chosen inverse `inv n` for each `φ n` with `n ≠ 0`, there is a
unique (pointwise) ring hom `ψ : Rat → R` extending `φ`.

holds_on Terms: host `Rat` numerator/denominator API
(`Rat.num_divInt_den`, `Rat.divInt_add_divInt`,
`Rat.divInt_mul_divInt`, `Rat.divInt_eq_divInt_iff`; IMPORTED), the
ring laws of `R`, and the inverse data `inv`/`hinv`. No inverse
choice is made here (inverses are supplied as data) and uniqueness
is pointwise (no function extensionality); the axiom footprint
nevertheless includes classical choice through core `Rat` lemma
proofs, as `#print axioms` shows.
Does NOT establish: the existence form without inverse data (next
theorem, at the price of choice), or the pairs-quotient construction
of `Rat`. -/
theorem rat_localization_universal_data {R : Type} (rR : CommRing R)
    (φ : RingHom commRingInt rR) (inv : Int → R)
    (hinv : ∀ n : Int, n ≠ 0 → rR.mul (φ.toFun n) (inv n) = rR.one) :
    ∃ ψ : RingHom commRingRat rR,
      (∀ n : Int, ψ.toFun (n : Rat) = φ.toFun n) ∧
      ∀ ψ' : RingHom commRingRat rR,
        (∀ n : Int, ψ'.toFun (n : Rat) = φ.toFun n) →
        ∀ q : Rat, ψ'.toFun q = ψ.toFun q := by
  -- The extension: numerator times chosen inverse of denominator.
  let ψFun : Rat → R := fun q =>
    rR.mul (φ.toFun q.num) (inv (q.den : Int))
  have hden : ∀ q : Rat, ((q.den : Int)) ≠ 0 := by
    intro q h
    apply Rat.den_nz q
    exact Int.ofNat_inj.mp h
  -- Key lemma: the value on a fraction `a /. b` is `φ a * inv b`,
  -- independent of the representative.
  have key : ∀ a b : Int, b ≠ 0 →
      ψFun (a /. b) = rR.mul (φ.toFun a) (inv b) := by
    intro a b hb
    have hcross : (a /. b).num * b = a * ((a /. b).den : Int) := by
      have h1 : (a /. b).num /. ((a /. b).den : Int) = a /. b :=
        Rat.num_divInt_den (a /. b)
      exact (Rat.divInt_eq_divInt_iff (hden (a /. b)) hb).mp h1
    show rR.mul (φ.toFun (a /. b).num) (inv ((a /. b).den : Int)) =
      rR.mul (φ.toFun a) (inv b)
    apply rR.div_eq_div_of_cross (u := φ.toFun ((a /. b).den : Int))
      (v := φ.toFun b)
    · exact hinv _ (hden (a /. b))
    · exact hinv b hb
    · calc rR.mul (φ.toFun (a /. b).num) (φ.toFun b)
          = φ.toFun ((a /. b).num * b) := (φ.map_mul _ _).symm
        _ = φ.toFun (a * ((a /. b).den : Int)) := by rw [hcross]
        _ = rR.mul (φ.toFun a) (φ.toFun ((a /. b).den : Int)) :=
            φ.map_mul _ _
  -- Chosen inverses respect products (by uniqueness of inverses).
  have inv_mul : ∀ m n : Int, m ≠ 0 → n ≠ 0 →
      inv (m * n) = rR.mul (inv m) (inv n) := by
    intro m n hm hn
    apply rR.inv_unique (u := φ.toFun (m * n))
    · exact hinv (m * n) (Int.mul_ne_zero hm hn)
    · rw [← commRingInt_mul, φ.map_mul]
      exact rR.mul_inv_mul (hinv m hm) (hinv n hn)
  have hinv_one : inv 1 = rR.one := by
    have h := hinv 1 (by decide)
    rw [← commRingInt_one, φ.map_one, rR.one_mul] at h
    exact h
  -- ψFun extends φ.
  have hext : ∀ n : Int, ψFun (n : Rat) = φ.toFun n := by
    intro n
    have hcast : (n : Rat) = n /. 1 := by
      rw [Rat.divInt_eq_div, show ((1 : Int) : Rat) = 1 from by decide,
        Rat.div_def, show (1 : Rat)⁻¹ = 1 from by
          have h := Rat.inv_mul_cancel 1 (by decide)
          rwa [Rat.mul_one] at h, Rat.mul_one]
    rw [hcast, key n 1 (by decide), hinv_one, rR.mul_one]
  refine ⟨⟨ψFun, ?_, ?_, ?_⟩, hext, ?_⟩
  · -- map_one
    have h1 : (1 : Rat) = (1 : Int) /. 1 := by
      rw [Rat.divInt_eq_div, show ((1 : Int) : Rat) = 1 from by decide,
        Rat.div_def, show (1 : Rat)⁻¹ = 1 from by
          have h := Rat.inv_mul_cancel 1 (by decide)
          rwa [Rat.mul_one] at h, Rat.mul_one]
    show ψFun 1 = rR.one
    rw [h1, key 1 1 (by decide), hinv_one, rR.mul_one,
      ← commRingInt_one, φ.map_one]
  · -- map_add
    intro q r
    have hq : q = q.num /. (q.den : Int) :=
      (Rat.num_divInt_den q).symm
    have hr : r = r.num /. (r.den : Int) :=
      (Rat.num_divInt_den r).symm
    have hsum : q + r =
        (q.num * (r.den : Int) + r.num * (q.den : Int)) /.
          ((q.den : Int) * (r.den : Int)) :=
      calc q + r = (q.num /. (q.den : Int)) +
            (r.num /. (r.den : Int)) := by
            rw [← hq, ← hr]
        _ = _ := Rat.divInt_add_divInt q.num r.num (hden q) (hden r)
    show ψFun (q + r) = rR.add (ψFun q) (ψFun r)
    rw [hsum, key _ _ (Int.mul_ne_zero (hden q) (hden r)),
      inv_mul _ _ (hden q) (hden r), ← commRingInt_add, φ.map_add,
      ← commRingInt_mul, φ.map_mul, ← commRingInt_mul, φ.map_mul,
      rR.add_mul]
    congr 1
    · -- (φ num_q * φ den_r) * (inv den_q * inv den_r)
      --   = φ num_q * inv den_q
      calc rR.mul (rR.mul (φ.toFun q.num) (φ.toFun (r.den : Int)))
            (rR.mul (inv (q.den : Int)) (inv (r.den : Int)))
          = rR.mul (rR.mul (φ.toFun q.num) (inv (q.den : Int)))
              (rR.mul (φ.toFun (r.den : Int)) (inv (r.den : Int))) :=
            rR.mul_mul_mul_comm _ _ _ _
        _ = rR.mul (φ.toFun q.num) (inv (q.den : Int)) := by
            rw [hinv _ (hden r), rR.mul_one]
    · calc rR.mul (rR.mul (φ.toFun r.num) (φ.toFun (q.den : Int)))
            (rR.mul (inv (q.den : Int)) (inv (r.den : Int)))
          = rR.mul (rR.mul (φ.toFun r.num) (inv (r.den : Int)))
              (rR.mul (φ.toFun (q.den : Int)) (inv (q.den : Int))) := by
            rw [rR.mul_comm (inv (q.den : Int)) (inv (r.den : Int))]
            exact rR.mul_mul_mul_comm _ _ _ _
        _ = rR.mul (φ.toFun r.num) (inv (r.den : Int)) := by
            rw [hinv _ (hden q), rR.mul_one]
  · -- map_mul
    intro q r
    have hq : q = q.num /. (q.den : Int) :=
      (Rat.num_divInt_den q).symm
    have hr : r = r.num /. (r.den : Int) :=
      (Rat.num_divInt_den r).symm
    have hprod : q * r =
        (q.num * r.num) /. ((q.den : Int) * (r.den : Int)) :=
      calc q * r = (q.num /. (q.den : Int)) *
            (r.num /. (r.den : Int)) := by
            rw [← hq, ← hr]
        _ = _ := Rat.divInt_mul_divInt q.num r.num
    show ψFun (q * r) = rR.mul (ψFun q) (ψFun r)
    rw [hprod, key _ _ (Int.mul_ne_zero (hden q) (hden r)),
      inv_mul _ _ (hden q) (hden r), ← commRingInt_mul, φ.map_mul]
    exact rR.mul_mul_mul_comm _ _ _ _
  · -- pointwise uniqueness
    intro ψ' hψ' q
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b : Int, b ≠ 0 ∧ q = a /. b :=
      ⟨q.num, (q.den : Int), hden q, (Rat.num_divInt_den q).symm⟩
    show ψ'.toFun (a /. b) = ψFun (a /. b)
    apply rR.eq_of_mul_eq_mul_of_unit (u := φ.toFun b) (v := inv b)
      (hinv b hb)
    calc rR.mul (ψ'.toFun (a /. b)) (φ.toFun b)
        = rR.mul (ψ'.toFun (a /. b)) (ψ'.toFun (b : Rat)) := by
          rw [hψ']
      _ = ψ'.toFun ((a /. b) * (b : Rat)) := (ψ'.map_mul _ _).symm
      _ = ψ'.toFun (a : Rat) := by
          congr 1
          rw [Rat.divInt_eq_div, Rat.div_mul_cancel]
          intro h
          exact hb (Rat.intCast_inj.mp (by rw [h]; decide))
      _ = φ.toFun a := hψ' a
      _ = rR.mul (ψFun (a /. b)) (φ.toFun b) := by
          rw [key a b hb, rR.mul_assoc,
            rR.mul_comm (inv b) (φ.toFun b), hinv b hb, rR.mul_one]

/-- Localization universal property, existence form: mere existence
of inverses suffices, at the price of classical choice to select
them. The selected inverses are forced pointwise by
`CommRing.inv_unique`, so the extension is still unique.

holds_on Terms: as in `rat_localization_universal_data`, plus
classical choice (`Classical.choice`) to choose inverse data from
existence.
Does NOT establish: a constructive extension from existence alone,
or the pairs-quotient construction of `Rat`. -/
theorem rat_localization_universal {R : Type} (rR : CommRing R)
    (φ : RingHom commRingInt rR)
    (hinv : ∀ n : Int, n ≠ 0 → ∃ i : R, rR.mul (φ.toFun n) i = rR.one) :
    ∃ ψ : RingHom commRingRat rR,
      (∀ n : Int, ψ.toFun (n : Rat) = φ.toFun n) ∧
      ∀ ψ' : RingHom commRingRat rR,
        (∀ n : Int, ψ'.toFun (n : Rat) = φ.toFun n) →
        ∀ q : Rat, ψ'.toFun q = ψ.toFun q := by
  classical
  have hex : ∀ n : Int, ∃ i : R, n ≠ 0 →
      rR.mul (φ.toFun n) i = rR.one := by
    intro n
    by_cases hn : n = 0
    · exact ⟨rR.zero, fun h => absurd hn h⟩
    · obtain ⟨i, hi⟩ := hinv n hn
      exact ⟨i, fun _ => hi⟩
  exact rat_localization_universal_data rR φ (fun n => (hex n).choose)
    (fun n hn => (hex n).choose_spec hn)

/-! ## Completion instances (UniversalLift interface)

The universal properties above, packaged as `UniversalExtension`
(completion) instances in the typed interface of
`AlephMonster/UniversalLift.lean`: structured targets are bundled
carriers, lawful morphisms are structure-preserving maps, `restrict`
is precomposition with the unit (forget), `extend` is the free
direction extracted from the proved universal property. Where
`extend` is extracted from an existence statement it uses classical
choice to select the extension; uniqueness up to pointwise equality
means the choice is forced, and the congruence fields record
exactly that. Host carriers `Nat`/`Int`/`Rat` remain IMPORTED.
Unlike `Engine.FreeLift`, these units are not surjective
(`natCast_not_surjective`, `intCast_not_surjective` below): the
relativization to lawful morphisms is what permits genuine
adjoining. -/

/-- Bundled additive commutative groups: the structured targets
for group completion. -/
def BundledAddCommGroup : Type 1 :=
  Σ A : Type, AddCommGroup A

/-- Bundled commutative rings: the structured targets for
localization and for adjoining `i` (EulerCore). -/
def BundledCommRing : Type 1 :=
  Σ R : Type, CommRing R

/-- A lawful morphism of additive commutative groups: preserves
zero and addition. (Zero preservation is derivable from additivity;
it is a field here so pushforward of monoid homs is direct.) -/
structure AddGroupHom {A B : Type} (G : AddCommGroup A)
    (H : AddCommGroup B) where
  toFun : A → B
  map_zero : toFun G.zero = H.zero
  map_add : ∀ x y, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- Identity lawful morphism of additive groups. -/
def addGroupHomId {A : Type} (G : AddCommGroup A) :
    AddGroupHom G G where
  toFun := id
  map_zero := rfl
  map_add _ _ := rfl

/-- Composition of lawful morphisms of additive groups
(`s` after `t`). -/
def addGroupHomComp {A B C : Type} {G : AddCommGroup A}
    {H : AddCommGroup B} {K : AddCommGroup C}
    (s : AddGroupHom H K) (t : AddGroupHom G H) :
    AddGroupHom G K where
  toFun := s.toFun ∘ t.toFun
  map_zero := by
    show s.toFun (t.toFun G.zero) = K.zero
    rw [t.map_zero, s.map_zero]
  map_add x y := by
    show s.toFun (t.toFun (G.add x y)) =
      K.add (s.toFun (t.toFun x)) (s.toFun (t.toFun y))
    rw [t.map_add, s.map_add]

/-- Identity ring hom (lawful morphism of bundled rings). -/
def ringHomId {R : Type} (rR : CommRing R) : RingHom rR rR where
  toFun := id
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Composition of ring homs (`s` after `t`). -/
def ringHomComp {R S T : Type} {rR : CommRing R} {rS : CommRing S}
    {rT : CommRing T} (s : RingHom rS rT) (t : RingHom rR rS) :
    RingHom rR rT where
  toFun := s.toFun ∘ t.toFun
  map_one := by
    show s.toFun (t.toFun rR.one) = rT.one
    rw [t.map_one, s.map_one]
  map_add x y := by
    show s.toFun (t.toFun (rR.add x y)) =
      rT.add (s.toFun (t.toFun x)) (s.toFun (t.toFun y))
    rw [t.map_add, s.map_add]
  map_mul x y := by
    show s.toFun (t.toFun (rR.mul x y)) =
      rT.mul (s.toFun (t.toFun x)) (s.toFun (t.toFun y))
    rw [t.map_mul, s.map_mul]

/-- An additive map into a group sends `0` to zero (derived, by
cancellation).

holds_on Terms: additivity of `g` and the group laws. -/
theorem additive_map_zero {A : Type} (G : AddCommGroup A)
    (g : Int → A) (hg : ∀ x y, g (x + y) = G.add (g x) (g y)) :
    g 0 = G.zero := by
  apply G.add_left_cancel (x := g 0)
  calc G.add (g 0) (g 0) = g (0 + 0) := (hg 0 0).symm
    _ = g 0 := by rw [Int.zero_add]
    _ = G.add (g 0) G.zero := (G.add_zero _).symm

/-! ### Instance: `Int` as group completion of `Nat`

Target: bundled additive commutative groups. Base data: monoid homs
`Nat → Y` (lawful maps from the base object into the forgotten
target). Upper data: additive maps `Int → Y`. `restrict` is
precomposition with `Nat → Int`; `extend` is
`int_grothendieck_universal`, selected by classical choice (forced
pointwise by uniqueness). -/

/-- Forget for group completion: restrict an additive map
`Int → Y` along `Nat → Int`. -/
def intCompletionRestrict (Y : BundledAddCommGroup)
    (u : { g : Int → Y.1 //
      ∀ x y, g (x + y) = Y.2.add (g x) (g y) }) :
    AddMonoidHom natMonoid Y.2.toAddCommMonoid where
  toFun n := u.1 (n : Int)
  map_zero := additive_map_zero Y.2 u.1 u.2
  map_add m n := by
    show u.1 ((m + n : Nat) : Int) = Y.2.add (u.1 (m : Int)) (u.1 (n : Int))
    rw [Int.natCast_add]
    exact u.2 _ _

/-- Free direction for group completion: extend a monoid hom
`Nat → Y` to an additive map `Int → Y`, via
`int_grothendieck_universal`. Classical choice selects the
extension; uniqueness in that theorem makes the selection forced
pointwise (see the instance's congruence/uniqueness fields).

holds_on Terms: host `Int` (IMPORTED) via
`int_grothendieck_universal`; classical choice for the selection. -/
noncomputable def intCompletionExtend (Y : BundledAddCommGroup)
    (f : AddMonoidHom natMonoid Y.2.toAddCommMonoid) :
    { g : Int → Y.1 // ∀ x y, g (x + y) = Y.2.add (g x) (g y) } :=
  ⟨(int_grothendieck_universal Y.2 f).choose,
    (int_grothendieck_universal Y.2 f).choose_spec.1.1⟩

/-- `Int` (IMPORTED host carrier) is the group completion of `Nat`
as a `UniversalExtension`: additive maps out of `Int` correspond,
naturally in the bundled additive-group target under additive
morphisms, to monoid homs out of `Nat`.

holds_on Terms: `int_grothendieck_universal` (host `Int`
IMPORTED); classical choice in `intCompletionExtend`.
Does NOT establish: the pairs-quotient construction of `Int`, a
completion functor on all monoids, or surjectivity of `Nat → Int`
(false: `natCast_not_surjective`). -/
noncomputable def intGroupCompletion : UniversalExtension where
  Target := BundledAddCommGroup
  BaseData Y := AddMonoidHom natMonoid Y.2.toAddCommMonoid
  UpperData Y := { g : Int → Y.1 //
    ∀ x y, g (x + y) = Y.2.add (g x) (g y) }
  BaseEq _ f f' := ∀ n, f.toFun n = f'.toFun n
  UpperEq _ u u' := ∀ z, u.1 z = u'.1 z
  baseEq_refl _ _ _ := rfl
  baseEq_symm _ _ _ h n := (h n).symm
  baseEq_trans _ _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  upperEq_refl _ _ _ := rfl
  upperEq_symm _ _ _ h z := (h z).symm
  upperEq_trans _ _ _ _ h₁ h₂ z := (h₁ z).trans (h₂ z)
  TargetHom Y Z := AddGroupHom Y.2 Z.2
  homId Y := addGroupHomId Y.2
  homComp s t := addGroupHomComp s t
  pushBase {Y Z} t f :=
    { toFun := t.toFun ∘ f.toFun
      map_zero := by
        show t.toFun (f.toFun natMonoid.zero) = Z.2.zero
        rw [f.map_zero]
        exact t.map_zero
      map_add := fun m n => by
        show t.toFun (f.toFun (natMonoid.add m n)) =
          Z.2.add (t.toFun (f.toFun m)) (t.toFun (f.toFun n))
        rw [f.map_add]
        exact t.map_add _ _ }
  pushUpper {Y Z} t u :=
    ⟨t.toFun ∘ u.1, fun x y => by
      show t.toFun (u.1 (x + y)) =
        Z.2.add (t.toFun (u.1 x)) (t.toFun (u.1 y))
      rw [u.2, t.map_add]⟩
  restrict := intCompletionRestrict
  extend := intCompletionExtend
  restrict_congr _ _ _ h n := h (n : Int)
  extend_congr Y {f f'} h z :=
    (int_grothendieck_universal Y.2 f').choose_spec.2
      (intCompletionExtend Y f).1
      (intCompletionExtend Y f).2
      (fun n => by
        show (int_grothendieck_universal Y.2 f).choose (n : Int) =
          f'.toFun n
        rw [(int_grothendieck_universal Y.2 f).choose_spec.1.2 n]
        exact h n) z
  pushBase_congr t _ _ h n := congrArg t.toFun (h n)
  pushUpper_congr t _ _ h z := congrArg t.toFun (h z)
  restrict_extend Y f n :=
    (int_grothendieck_universal Y.2 f).choose_spec.1.2 n
  extend_restrict Y u z :=
    ((int_grothendieck_universal Y.2
      (intCompletionRestrict Y u)).choose_spec.2 u.1 u.2
      (fun _ => rfl) z).symm
  restrict_natural _ _ _ := rfl
  pushBase_id _ _ _ := rfl
  pushBase_comp _ _ _ _ := rfl
  pushUpper_id _ _ _ := rfl
  pushUpper_comp _ _ _ _ := rfl

/-! ### Instance: `Rat` as localization of `Int`

Target: bundled commutative rings. Base data: a ring hom
`φ : Int → Y` together with chosen inverses `inv n` of `φ n` for
`n ≠ 0` (data form, as in `rat_localization_universal_data`).
Upper data: ring homs `Rat → Y`. `restrict` is precomposition with
`Int → Rat`, with inverse data read off as `ψ (n⁻¹)`; `extend` is
`rat_localization_universal_data`, selected by classical choice
(forced pointwise by uniqueness). `BaseEq` is pointwise equality
of `φ` and of the chosen inverses at nonzero `n` (the latter are
in fact forced by `CommRing.inv_unique`). -/

/-- Base data for localization into a bundled ring `Y`: a ring hom
from `Int` plus chosen inverses of the images of nonzero integers. -/
structure RatLocalizationData (Y : BundledCommRing) where
  φ : RingHom commRingInt Y.2
  inv : Int → Y.1
  hinv : ∀ n : Int, n ≠ 0 → Y.2.mul (φ.toFun n) (inv n) = Y.2.one

/-- A ring hom out of `Rat` inverts the image of every nonzero
integer, with inverse the image of the inverse in `Rat`.

holds_on Terms: host `Rat` inverse lemmas (IMPORTED). -/
theorem ringHom_intCast_inv_mul {R : Type} {rR : CommRing R}
    (ψ : RingHom commRingRat rR) {n : Int} (hn : n ≠ 0) :
    rR.mul (ψ.toFun (n : Rat)) (ψ.toFun ((n : Rat)⁻¹)) = rR.one := by
  have hne : (n : Rat) ≠ 0 := by
    intro h
    apply hn
    apply Rat.intCast_inj.mp
    rw [h]
    decide
  calc rR.mul (ψ.toFun (n : Rat)) (ψ.toFun ((n : Rat)⁻¹))
      = ψ.toFun ((n : Rat) * (n : Rat)⁻¹) := (ψ.map_mul _ _).symm
    _ = ψ.toFun 1 := by rw [Rat.mul_inv_cancel _ hne]
    _ = rR.one := ψ.map_one

/-- Forget for localization: restrict a ring hom `Rat → Y` along
`Int → Rat`, reading inverse data off the hom. -/
def ratLocalizationRestrict (Y : BundledCommRing)
    (ψ : RingHom commRingRat Y.2) : RatLocalizationData Y where
  φ := ringHomComp ψ intCastHom
  inv n := ψ.toFun ((n : Rat)⁻¹)
  hinv _n hn := ringHom_intCast_inv_mul ψ hn

/-- Free direction for localization, via
`rat_localization_universal_data`. Classical choice selects the
extension; uniqueness there makes it forced pointwise.

holds_on Terms: host `Rat` (IMPORTED) via
`rat_localization_universal_data`; classical choice for the
selection. -/
noncomputable def ratLocalizationExtend (Y : BundledCommRing)
    (d : RatLocalizationData Y) : RingHom commRingRat Y.2 :=
  (rat_localization_universal_data Y.2 d.φ d.inv d.hinv).choose

/-- `Rat` (IMPORTED host carrier) is the localization of `Int` at
the nonzero integers, as a `UniversalExtension`: ring homs out of
`Rat` correspond, naturally in the bundled-ring target under ring
homs, to ring homs out of `Int` equipped with chosen inverses of
nonzero integers.

holds_on Terms: `rat_localization_universal_data` (host `Rat`
IMPORTED); classical choice in `ratLocalizationExtend`.
Does NOT establish: the pairs-quotient construction of `Rat`, a
localization functor on all rings, the existence-of-inverses form
without chosen data as base data (that form is
`rat_localization_universal`, at the price of choice), or
surjectivity of `Int → Rat` (false: `intCast_not_surjective`). -/
noncomputable def ratLocalization : UniversalExtension where
  Target := BundledCommRing
  BaseData := RatLocalizationData
  UpperData Y := RingHom commRingRat Y.2
  BaseEq _ d d' := (∀ n, d.φ.toFun n = d'.φ.toFun n) ∧
    ∀ n, n ≠ 0 → d.inv n = d'.inv n
  UpperEq _ ψ ψ' := ∀ q, ψ.toFun q = ψ'.toFun q
  baseEq_refl _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  baseEq_symm _ _ _ h :=
    ⟨fun n => (h.1 n).symm, fun n hn => (h.2 n hn).symm⟩
  baseEq_trans _ _ _ _ h₁ h₂ :=
    ⟨fun n => (h₁.1 n).trans (h₂.1 n),
     fun n hn => (h₁.2 n hn).trans (h₂.2 n hn)⟩
  upperEq_refl _ _ _ := rfl
  upperEq_symm _ _ _ h q := (h q).symm
  upperEq_trans _ _ _ _ h₁ h₂ q := (h₁ q).trans (h₂ q)
  TargetHom Y Z := RingHom Y.2 Z.2
  homId Y := ringHomId Y.2
  homComp s t := ringHomComp s t
  pushBase {Y Z} t d :=
    { φ := ringHomComp t d.φ
      inv := fun n => t.toFun (d.inv n)
      hinv := fun n hn => by
        show Z.2.mul (t.toFun (d.φ.toFun n)) (t.toFun (d.inv n)) =
          Z.2.one
        rw [← t.map_mul, d.hinv n hn, t.map_one] }
  pushUpper t ψ := ringHomComp t ψ
  restrict := ratLocalizationRestrict
  extend := ratLocalizationExtend
  restrict_congr _ _ _ h :=
    ⟨fun n => h (n : Rat), fun n _ => h ((n : Rat)⁻¹)⟩
  extend_congr Y {d d'} h q :=
    (rat_localization_universal_data Y.2 d'.φ d'.inv
      d'.hinv).choose_spec.2 (ratLocalizationExtend Y d)
      (fun n => by
        show (rat_localization_universal_data Y.2 d.φ d.inv
          d.hinv).choose.toFun (n : Rat) = d'.φ.toFun n
        rw [(rat_localization_universal_data Y.2 d.φ d.inv
          d.hinv).choose_spec.1 n]
        exact h.1 n) q
  pushBase_congr t _ _ h :=
    ⟨fun n => congrArg t.toFun (h.1 n),
     fun n hn => congrArg t.toFun (h.2 n hn)⟩
  pushUpper_congr t _ _ h q := congrArg t.toFun (h q)
  restrict_extend Y d :=
    ⟨fun n => (rat_localization_universal_data Y.2 d.φ d.inv
        d.hinv).choose_spec.1 n,
     fun n hn => Y.2.inv_unique
       (by
         show Y.2.mul (d.φ.toFun n)
           ((rat_localization_universal_data Y.2 d.φ d.inv
             d.hinv).choose.toFun ((n : Rat)⁻¹)) = Y.2.one
         rw [← (rat_localization_universal_data Y.2 d.φ d.inv
           d.hinv).choose_spec.1 n]
         exact ringHom_intCast_inv_mul _ hn)
       (d.hinv n hn)⟩
  extend_restrict Y ψ q :=
    ((rat_localization_universal_data Y.2
      (ratLocalizationRestrict Y ψ).φ
      (ratLocalizationRestrict Y ψ).inv
      (ratLocalizationRestrict Y ψ).hinv).choose_spec.2 ψ
      (fun _ => rfl) q).symm
  restrict_natural _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  pushBase_id _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  pushBase_comp _ _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  pushUpper_id _ _ _ := rfl
  pushUpper_comp _ _ _ _ := rfl

/-! ### Instance: `Nat` as natural number object (initiality form)

Target: bundled pointed endomaps (carrier, point, step). Base data
is trivial (`PUnit`): the target structure itself is the base
datum, so this is INITIALITY, not an adjunction with nontrivial
base maps — there is no base object whose lawful maps into a
pointed endomap carry more than the point/step, which already live
in the target. Upper data: lawful maps from the host `Nat` NNO
instance (`natNNO`, IMPORTED carrier) into the target, i.e.
point/step-preserving maps. `extend` is the recursor `natIter`;
uniqueness is `natNNO.iter_unique`. A cleaner adjunction form
(base category of pointed endomaps with a free NNO functor) is NOT
claimed: named obligation `NNO-ADJUNCTION` — it would require a
varying source, which the `UniversalExtension` interface
deliberately does not price. -/

/-- A bundled pointed endomap: carrier, distinguished point, step.
The structured targets for NNO initiality. -/
structure PointedEndomap where
  X : Type
  point : X
  step : X → X

/-- A lawful morphism of pointed endomaps: preserves point and
step. -/
structure PointedEndomapHom (Y Z : PointedEndomap) where
  toFun : Y.X → Z.X
  map_point : toFun Y.point = Z.point
  map_step : ∀ x, toFun (Y.step x) = Z.step (toFun x)

/-- Identity lawful morphism of pointed endomaps. -/
def pointedEndomapHomId (Y : PointedEndomap) :
    PointedEndomapHom Y Y where
  toFun := id
  map_point := rfl
  map_step _ := rfl

/-- Composition of lawful morphisms of pointed endomaps
(`s` after `t`). -/
def pointedEndomapHomComp {Y Z W : PointedEndomap}
    (s : PointedEndomapHom Z W) (t : PointedEndomapHom Y Z) :
    PointedEndomapHom Y W where
  toFun := s.toFun ∘ t.toFun
  map_point := by
    show s.toFun (t.toFun Y.point) = W.point
    rw [t.map_point, s.map_point]
  map_step x := by
    show s.toFun (t.toFun (Y.step x)) =
      W.step (s.toFun (t.toFun x))
    rw [t.map_step, s.map_step]

/-- Host `Nat` (IMPORTED carrier, `natNNO`) is initial among
pointed endomaps, packaged as a `UniversalExtension` with trivial
base data: lawful maps `Nat → Y` correspond (uniquely, pointwise)
to the unique base datum, naturally in `Y`. `extend` is the
recursor; no choice is used.

holds_on Terms: `natNNO` (host `Nat` IMPORTED).
Does NOT establish: an adjunction with varying source (named
obligation `NNO-ADJUNCTION` above), or that every NNO is `Nat` on
the nose (initiality gives unique isomorphism, not equality). -/
def natNNOInitial : UniversalExtension where
  Target := PointedEndomap
  BaseData _ := PUnit
  UpperData Y := { f : Nat → Y.X //
    f 0 = Y.point ∧ ∀ n, f (Nat.succ n) = Y.step (f n) }
  BaseEq _ _ _ := True
  UpperEq _ u u' := ∀ n, u.1 n = u'.1 n
  baseEq_refl _ _ := True.intro
  baseEq_symm _ _ _ _ := True.intro
  baseEq_trans _ _ _ _ _ _ := True.intro
  upperEq_refl _ _ _ := rfl
  upperEq_symm _ _ _ h n := (h n).symm
  upperEq_trans _ _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  TargetHom := PointedEndomapHom
  homId := pointedEndomapHomId
  homComp s t := pointedEndomapHomComp s t
  pushBase _ _ := PUnit.unit
  pushUpper {Y Z} t u :=
    ⟨t.toFun ∘ u.1, by
      show t.toFun (u.1 0) = Z.point
      rw [u.2.1, t.map_point],
     fun n => by
       show t.toFun (u.1 (Nat.succ n)) = Z.step (t.toFun (u.1 n))
       rw [u.2.2, t.map_step]⟩
  restrict _ _ := PUnit.unit
  extend Y _ := ⟨natIter Y.point Y.step, rfl, fun _ => rfl⟩
  restrict_congr _ _ _ _ := True.intro
  extend_congr Y _ _ _ n := rfl
  pushBase_congr _ _ _ _ := True.intro
  pushUpper_congr t _ _ h n := congrArg t.toFun (h n)
  restrict_extend _ _ := True.intro
  extend_restrict Y u n :=
    (natNNO.iter_unique Y.point Y.step u.1 u.2.1 u.2.2 n).symm
  restrict_natural _ _ := True.intro
  pushBase_id _ _ := True.intro
  pushBase_comp _ _ _ := True.intro
  pushUpper_id _ _ _ := rfl
  pushUpper_comp _ _ _ _ := rfl

/-! ### Non-surjectivity witnesses: completion does not collapse

The units of the completions above genuinely adjoin: each misses
an element, in contrast to `Engine.FreeLift.freeLift_unit_bijective`.
Stated via `Extension.Missed` / `Extension.not_surjective_of_missed`. -/

/-- The unit of group completion as a bare extension. -/
def natIntExtension : Extension Nat Int where
  η n := (n : Int)

/-- `-1` is missed by `Nat → Int`: group completion adjoins.

holds_on Terms: host `Int` (IMPORTED), via `int_add_inv_one`. -/
theorem natIntExtension_missed_neg_one :
    natIntExtension.Missed (-1) := by
  intro n hn
  have h : (n : Int) = -1 := hn
  omega

/-- `Nat → Int` is not surjective: completion does not collapse
like the unrestricted `Engine.FreeLift`. -/
theorem natCast_not_surjective :
    ¬ Function.Surjective (fun n : Nat => (n : Int)) :=
  natIntExtension.not_surjective_of_missed
    natIntExtension_missed_neg_one

/-- The unit of localization as a bare extension. -/
def intRatExtension : Extension Int Rat where
  η n := (n : Rat)

/-- `1/2` is missed by `Int → Rat`: localization adjoins.

holds_on Terms: host `Rat` (IMPORTED), via `rat_inv_two`. -/
theorem intRatExtension_missed_half :
    intRatExtension.Missed (1 / 2) := by
  intro n hn
  have h : (n : Rat) = 1 / 2 := hn
  have h2 : ((2 * n : Int) : Rat) = ((1 : Int) : Rat) := by
    rw [Rat.intCast_mul,
      show ((2 : Int) : Rat) = 2 from by decide,
      show ((1 : Int) : Rat) = 1 from by decide, h]
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.mul_inv_cancel 2 (by decide)
  have h3 : 2 * n = 1 := Rat.intCast_inj.mp h2
  omega

/-- `Int → Rat` is not surjective: localization does not collapse
like the unrestricted `Engine.FreeLift`. -/
theorem intCast_not_surjective :
    ¬ Function.Surjective (fun n : Int => (n : Rat)) :=
  intRatExtension.not_surjective_of_missed
    intRatExtension_missed_half

/-! ## Constructed `Z`: pairs quotient (not host `Int`)

Evidence class: CONSTRUCTED + universal. The carrier below is
built here as `(Nat × Nat) / ~`, `(a,b) ~ (c,d) ↔ a + d = c + b`,
with additive group structure, the Grothendieck universal property
proved from the construction, and an explicit identification with
host `Int` (IMPORTED) afterwards. The host instance
`intGroupCompletion` above remains as IMPORTED-host evidence; this
section is the generation claim, and it does not wrap host `Int`:
no host `Int` operation is used in the carrier, group laws, or
universal property (only `Nat` addition and `omega` on `Nat`
equations). -/

namespace AddCommGroup

variable {A : Type} (G : AddCommGroup A)

/-- Middle-four interchange for group addition (derived). -/
theorem add_add_add_comm (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [← G.add_assoc (G.add a b) c d, G.add_assoc a b c,
    G.add_comm b c, ← G.add_assoc a c b, G.add_assoc (G.add a c) b d]

/-- `-(0) = 0` (derived via uniqueness of inverses). -/
theorem neg_zero : G.neg G.zero = G.zero :=
  (G.neg_unique (G.add_zero G.zero)).symm

/-- Cancellation form used in the pairs-quotient universal
property: `(p + q) + (r + (-p)) = r + q` (derived). -/
theorem add_add_add_neg_cancel (p q r : A) :
    G.add (G.add p q) (G.add r (G.neg p)) = G.add r q := by
  calc G.add (G.add p q) (G.add r (G.neg p))
      = G.add (G.add (G.add p q) r) (G.neg p) :=
        (G.add_assoc _ _ _).symm
    _ = G.add (G.add (G.add r q) p) (G.neg p) := by
        congr 1
        rw [G.add_comm (G.add p q) r, G.add_comm p q,
          ← G.add_assoc]
    _ = G.add r q := by
        rw [G.add_assoc, G.add_neg_cancel, G.add_zero]

end AddCommGroup

/-- Additive maps out of any pointed additive structure with
`zeroX + zeroX = zeroX` send zero to zero (derived by
cancellation). Generalizes `additive_map_zero`. -/
theorem additive_map_zero_of {X A : Type} (G : AddCommGroup A)
    (zeroX : X) (addX : X → X → X) (hz : addX zeroX zeroX = zeroX)
    (g : X → A) (hg : ∀ x y, g (addX x y) = G.add (g x) (g y)) :
    g zeroX = G.zero := by
  apply G.add_left_cancel (x := g zeroX)
  calc G.add (g zeroX) (g zeroX) = g (addX zeroX zeroX) :=
        (hg zeroX zeroX).symm
    _ = g zeroX := by rw [hz]
    _ = G.add (g zeroX) G.zero := (G.add_zero _).symm

/-- The equivalence relation on pairs: `(a,b) ~ (c,d)` iff
`a + d = c + b` (same formal difference). -/
def intPairSetoid : Setoid (Nat × Nat) where
  r p q := p.1 + q.2 = q.1 + p.2
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => by omega⟩

/-- CONSTRUCTED integers: pairs of naturals modulo the formal-
difference relation. Not host `Int`. -/
abbrev IntPairs : Type := Quotient intPairSetoid

/-- Class of the pair `(a, b)`, the formal difference `a - b`. -/
def IntPairs.mk (a b : Nat) : IntPairs :=
  Quotient.mk intPairSetoid (a, b)

/-- Equality of classes is the cross equation. -/
theorem IntPairs.mk_eq_mk {a b c d : Nat} :
    IntPairs.mk a b = IntPairs.mk c d ↔ a + d = c + b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Addition of formal differences, componentwise on
representatives; well-defined by the cross equations. -/
def IntPairs.add (x y : IntPairs) : IntPairs :=
  Quotient.lift₂ (fun p q => IntPairs.mk (p.1 + q.1) (p.2 + q.2))
    (by
      intro p q p' q' hp hq
      apply Quotient.sound
      show (p.1 + q.1) + (p'.2 + q'.2) =
        (p'.1 + q'.1) + (p.2 + q.2)
      have hp' : p.1 + p'.2 = p'.1 + p.2 := hp
      have hq' : q.1 + q'.2 = q'.1 + q.2 := hq
      omega) x y

theorem IntPairs.add_mk (a b c d : Nat) :
    IntPairs.add (IntPairs.mk a b) (IntPairs.mk c d) =
      IntPairs.mk (a + c) (b + d) := rfl

/-- Negation of a formal difference: swap the pair. -/
def IntPairs.neg (x : IntPairs) : IntPairs :=
  Quotient.lift (fun p => IntPairs.mk p.2 p.1)
    (by
      intro p q hpq
      apply Quotient.sound
      show p.2 + q.1 = q.2 + p.1
      have h : p.1 + q.2 = q.1 + p.2 := hpq
      omega) x

theorem IntPairs.neg_mk (a b : Nat) :
    IntPairs.neg (IntPairs.mk a b) = IntPairs.mk b a := rfl

/-- Zero formal difference. -/
def IntPairs.zero : IntPairs := IntPairs.mk 0 0

/-- The unit `Nat → IntPairs`, `n ↦ [(n, 0)]`. -/
def IntPairs.ofNat (n : Nat) : IntPairs := IntPairs.mk n 0

/-- CONSTRUCTED additive commutative group structure on
`IntPairs`. Laws are checked on representatives; only `Nat`
addition is used.

holds_on Terms: the quotient construction above.
Does NOT establish: identification with host `Int` (separate,
`intPairsToInt` below), or any multiplicative structure. -/
def intPairsGroup : AddCommGroup IntPairs where
  zero := IntPairs.zero
  add := IntPairs.add
  add_comm x y := by
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        show IntPairs.mk (a + c) (b + d) = IntPairs.mk (c + a) (d + b)
        rw [Nat.add_comm a c, Nat.add_comm b d]
  add_assoc x y z := by
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        induction z using Quotient.inductionOn with
        | _ r =>
          obtain ⟨a, b⟩ := p
          obtain ⟨c, d⟩ := q
          obtain ⟨e, f⟩ := r
          show IntPairs.mk (a + c + e) (b + d + f) =
            IntPairs.mk (a + (c + e)) (b + (d + f))
          rw [Nat.add_assoc, Nat.add_assoc]
  add_zero x := by
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨a, b⟩ := p
      show IntPairs.mk (a + 0) (b + 0) = IntPairs.mk a b
      rw [Nat.add_zero, Nat.add_zero]
  neg := IntPairs.neg
  add_neg_cancel x := by
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨a, b⟩ := p
      show IntPairs.mk (a + b) (b + a) = IntPairs.mk 0 0
      rw [IntPairs.mk_eq_mk]
      omega

/-- Grothendieck universal property of the CONSTRUCTED `IntPairs`:
every monoid hom `Nat → A` into an additive commutative group
extends uniquely (pointwise) to an additive map `IntPairs → A`
along `IntPairs.ofNat`. Proved from the construction; host `Int`
is not used.

holds_on Terms: the pairs-quotient construction and the group
laws of `A`. Constructive (no choice in the extension; uniqueness
pointwise).
Does NOT establish: identification with host `Int` (below), or a
multiplicative universal property. -/
theorem intPairs_grothendieck_universal {A : Type}
    (G : AddCommGroup A)
    (f : AddMonoidHom natMonoid G.toAddCommMonoid) :
    ∃ g : IntPairs → A,
      ((∀ x y, g (IntPairs.add x y) = G.add (g x) (g y)) ∧
        ∀ n : Nat, g (IntPairs.ofNat n) = f.toFun n) ∧
      ∀ g' : IntPairs → A,
        (∀ x y, g' (IntPairs.add x y) = G.add (g' x) (g' y)) →
        (∀ n : Nat, g' (IntPairs.ofNat n) = f.toFun n) →
        ∀ z, g' z = g z := by
  let g : IntPairs → A := Quotient.lift
    (fun p => G.add (f.toFun p.1) (G.neg (f.toFun p.2)))
    (by
      intro p q hpq
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      have h : a + d = c + b := hpq
      have key : G.add (f.toFun a) (f.toFun d) =
          G.add (f.toFun c) (f.toFun b) := by
        calc G.add (f.toFun a) (f.toFun d) = f.toFun (a + d) :=
              (f.map_add a d).symm
          _ = f.toFun (c + b) := by rw [h]
          _ = G.add (f.toFun c) (f.toFun b) := f.map_add c b
      show G.add (f.toFun a) (G.neg (f.toFun b)) =
        G.add (f.toFun c) (G.neg (f.toFun d))
      apply G.add_left_cancel (x := G.add (f.toFun b) (f.toFun d))
      calc G.add (G.add (f.toFun b) (f.toFun d))
            (G.add (f.toFun a) (G.neg (f.toFun b)))
          = G.add (f.toFun a) (f.toFun d) :=
            G.add_add_add_neg_cancel _ _ _
        _ = G.add (f.toFun c) (f.toFun b) := key
        _ = G.add (G.add (f.toFun b) (f.toFun d))
            (G.add (f.toFun c) (G.neg (f.toFun d))) := by
            rw [G.add_comm (f.toFun b) (f.toFun d)]
            exact (G.add_add_add_neg_cancel _ _ _).symm)
  have hg_mk : ∀ a b : Nat,
      g (IntPairs.mk a b) = G.add (f.toFun a) (G.neg (f.toFun b)) :=
    fun _ _ => rfl
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        show g (IntPairs.mk (a + c) (b + d)) =
          G.add (g (IntPairs.mk a b)) (g (IntPairs.mk c d))
        have hf_add : ∀ m n : Nat,
            f.toFun (m + n) = G.add (f.toFun m) (f.toFun n) :=
          fun m n => f.map_add m n
        rw [hg_mk, hg_mk, hg_mk, hf_add a c, hf_add b d,
          G.neg_add]
        exact G.add_add_add_comm _ _ _ _
  · intro n
    show g (IntPairs.mk n 0) = f.toFun n
    rw [hg_mk]
    have hf0 : f.toFun 0 = G.zero := f.map_zero
    rw [hf0, G.neg_zero, G.add_zero]
  · intro g' hg'_add hg'_ext z
    induction z using Quotient.inductionOn with
    | _ p =>
      obtain ⟨a, b⟩ := p
      have hdecomp : IntPairs.mk a b =
          IntPairs.add (IntPairs.mk a 0) (IntPairs.mk 0 b) := by
        show IntPairs.mk a b = IntPairs.mk (a + 0) (0 + b)
        rw [Nat.add_zero, Nat.zero_add]
      have hg'_ext' : ∀ n : Nat,
          g' (IntPairs.mk n 0) = f.toFun n := hg'_ext
      have hneg : g' (IntPairs.mk 0 b) = G.neg (f.toFun b) := by
        apply G.neg_unique
        calc G.add (f.toFun b) (g' (IntPairs.mk 0 b))
            = g' (IntPairs.add (IntPairs.mk b 0) (IntPairs.mk 0 b)) := by
              rw [hg'_add, hg'_ext' b]
          _ = g' (IntPairs.mk 0 0) := by
              congr 1
              show IntPairs.mk (b + 0) (0 + b) = IntPairs.mk 0 0
              rw [IntPairs.mk_eq_mk]
              omega
          _ = G.zero := by
              have h0 := hg'_ext 0
              rw [show f.toFun 0 = G.zero from f.map_zero] at h0
              exact h0
      show g' (IntPairs.mk a b) = g (IntPairs.mk a b)
      calc g' (IntPairs.mk a b)
          = G.add (g' (IntPairs.mk a 0)) (g' (IntPairs.mk 0 b)) := by
            rw [hdecomp, hg'_add]
        _ = G.add (f.toFun a) (G.neg (f.toFun b)) := by
            rw [hg'_ext' a, hneg]
        _ = g (IntPairs.mk a b) := (hg_mk a b).symm

/-- Forget for constructed group completion: restrict an additive
map `IntPairs → Y` along `Nat → IntPairs`. -/
def intPairsCompletionRestrict (Y : BundledAddCommGroup)
    (u : { g : IntPairs → Y.1 //
      ∀ x y, g (IntPairs.add x y) = Y.2.add (g x) (g y) }) :
    AddMonoidHom natMonoid Y.2.toAddCommMonoid where
  toFun n := u.1 (IntPairs.ofNat n)
  map_zero := additive_map_zero_of Y.2 (IntPairs.mk 0 0)
    IntPairs.add rfl u.1 u.2
  map_add m n := by
    show u.1 (IntPairs.add (IntPairs.mk m 0) (IntPairs.mk n 0)) =
      Y.2.add (u.1 (IntPairs.mk m 0)) (u.1 (IntPairs.mk n 0))
    exact u.2 _ _

/-- Free direction for constructed group completion, via
`intPairs_grothendieck_universal`. Classical choice selects the
extension; uniqueness makes it forced pointwise.

holds_on Terms: the constructed carrier; classical choice for the
selection. -/
noncomputable def intPairsCompletionExtend
    (Y : BundledAddCommGroup)
    (f : AddMonoidHom natMonoid Y.2.toAddCommMonoid) :
    { g : IntPairs → Y.1 //
      ∀ x y, g (IntPairs.add x y) = Y.2.add (g x) (g y) } :=
  ⟨(intPairs_grothendieck_universal Y.2 f).choose,
    (intPairs_grothendieck_universal Y.2 f).choose_spec.1.1⟩

/-- CONSTRUCTED group completion as a `UniversalExtension`: the
completion object is `IntPairs` (built here), not host `Int`.
Additive maps out of `IntPairs` correspond, naturally in the
bundled additive-group target, to monoid homs out of `Nat`.

holds_on Terms: `intPairs_grothendieck_universal`; classical
choice in `intPairsCompletionExtend`.
Does NOT establish: identification with host `Int` as part of the
instance (that is `intPairsToInt`/`intToIntPairs` below), or a
completion functor on all monoids. -/
noncomputable def intPairsGroupCompletion : UniversalExtension where
  Target := BundledAddCommGroup
  BaseData Y := AddMonoidHom natMonoid Y.2.toAddCommMonoid
  UpperData Y := { g : IntPairs → Y.1 //
    ∀ x y, g (IntPairs.add x y) = Y.2.add (g x) (g y) }
  BaseEq _ f f' := ∀ n, f.toFun n = f'.toFun n
  UpperEq _ u u' := ∀ z, u.1 z = u'.1 z
  baseEq_refl _ _ _ := rfl
  baseEq_symm _ _ _ h n := (h n).symm
  baseEq_trans _ _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  upperEq_refl _ _ _ := rfl
  upperEq_symm _ _ _ h z := (h z).symm
  upperEq_trans _ _ _ _ h₁ h₂ z := (h₁ z).trans (h₂ z)
  TargetHom Y Z := AddGroupHom Y.2 Z.2
  homId Y := addGroupHomId Y.2
  homComp s t := addGroupHomComp s t
  pushBase {Y Z} t f :=
    { toFun := t.toFun ∘ f.toFun
      map_zero := by
        show t.toFun (f.toFun natMonoid.zero) = Z.2.zero
        rw [f.map_zero]
        exact t.map_zero
      map_add := fun m n => by
        show t.toFun (f.toFun (natMonoid.add m n)) =
          Z.2.add (t.toFun (f.toFun m)) (t.toFun (f.toFun n))
        rw [f.map_add]
        exact t.map_add _ _ }
  pushUpper {Y Z} t u :=
    ⟨t.toFun ∘ u.1, fun x y => by
      show t.toFun (u.1 (IntPairs.add x y)) =
        Z.2.add (t.toFun (u.1 x)) (t.toFun (u.1 y))
      rw [u.2, t.map_add]⟩
  restrict := intPairsCompletionRestrict
  extend := intPairsCompletionExtend
  restrict_congr _ _ _ h n := h (IntPairs.ofNat n)
  extend_congr Y {f f'} h z :=
    (intPairs_grothendieck_universal Y.2 f').choose_spec.2
      (intPairsCompletionExtend Y f).1
      (intPairsCompletionExtend Y f).2
      (fun n => by
        show (intPairs_grothendieck_universal Y.2 f).choose
            (IntPairs.ofNat n) = f'.toFun n
        rw [(intPairs_grothendieck_universal Y.2 f).choose_spec.1.2 n]
        exact h n) z
  pushBase_congr t _ _ h n := congrArg t.toFun (h n)
  pushUpper_congr t _ _ h z := congrArg t.toFun (h z)
  restrict_extend Y f n :=
    (intPairs_grothendieck_universal Y.2 f).choose_spec.1.2 n
  extend_restrict Y u z :=
    ((intPairs_grothendieck_universal Y.2
      (intPairsCompletionRestrict Y u)).choose_spec.2 u.1 u.2
      (fun _ => rfl) z).symm
  restrict_natural _ _ _ := rfl
  pushBase_id _ _ _ := rfl
  pushBase_comp _ _ _ _ := rfl
  pushUpper_id _ _ _ := rfl
  pushUpper_comp _ _ _ _ := rfl

/-- Identification of the constructed carrier with host `Int`
(IMPORTED): `[(a,b)] ↦ a - b`. This map is where host `Int`
enters; the construction above does not use it. -/
def intPairsToInt : IntPairs → Int :=
  Quotient.lift (fun p => (p.1 : Int) - (p.2 : Int))
    (by
      intro p q hpq
      have h : p.1 + q.2 = q.1 + p.2 := hpq
      show (p.1 : Int) - (p.2 : Int) = (q.1 : Int) - (q.2 : Int)
      omega)

theorem intPairsToInt_mk (a b : Nat) :
    intPairsToInt (IntPairs.mk a b) = (a : Int) - (b : Int) := rfl

/-- Inverse identification: host `Int` (IMPORTED) into the
constructed carrier, by sign cases. -/
def intToIntPairs : Int → IntPairs
  | Int.ofNat n => IntPairs.mk n 0
  | Int.negSucc n => IntPairs.mk 0 (n + 1)

/-- The identification is a bijection, constructed-to-host
direction: every formal difference is recovered from its value in
host `Int`. -/
theorem intToIntPairs_intPairsToInt (x : IntPairs) :
    intToIntPairs (intPairsToInt x) = x := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨a, b⟩ := p
    show intToIntPairs ((a : Int) - (b : Int)) = IntPairs.mk a b
    cases h : (a : Int) - (b : Int) with
    | ofNat n =>
      show IntPairs.mk n 0 = IntPairs.mk a b
      rw [IntPairs.mk_eq_mk]
      rw [show Int.ofNat n = (n : Int) from rfl] at h
      omega
    | negSucc n =>
      show IntPairs.mk 0 (n + 1) = IntPairs.mk a b
      rw [IntPairs.mk_eq_mk]
      omega

/-- The identification is a bijection, host-to-constructed
direction. -/
theorem intPairsToInt_intToIntPairs (z : Int) :
    intPairsToInt (intToIntPairs z) = z := by
  cases z with
  | ofNat n =>
    show (n : Int) - (0 : Int) = Int.ofNat n
    rw [show Int.ofNat n = (n : Int) from rfl]
    omega
  | negSucc n =>
    show (0 : Int) - ((n + 1 : Nat) : Int) = Int.negSucc n
    rw [Int.natCast_add, Int.natCast_one]
    omega

/-- The identification preserves addition: the constructed group
is the host group, as groups. -/
theorem intPairsToInt_add (x y : IntPairs) :
    intPairsToInt (IntPairs.add x y) =
      intPairsToInt x + intPairsToInt y := by
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q =>
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      show ((a + c : Nat) : Int) - ((b + d : Nat) : Int) =
        ((a : Int) - (b : Int)) + ((c : Int) - (d : Int))
      rw [Int.natCast_add, Int.natCast_add]
      omega

/-- The unit of constructed group completion as a bare extension. -/
def natIntPairsExtension : Extension Nat IntPairs where
  η := IntPairs.ofNat

/-- `[(0,1)]` (the constructed `-1`) is missed by
`Nat → IntPairs`: the constructed completion genuinely adjoins,
with no host `Int` involved. -/
theorem natIntPairsExtension_missed :
    natIntPairsExtension.Missed (IntPairs.mk 0 1) := by
  intro n hn
  have h : IntPairs.mk n 0 = IntPairs.mk 0 1 := hn
  rw [IntPairs.mk_eq_mk] at h
  omega

/-- `Nat → IntPairs` is not surjective. -/
theorem intPairs_ofNat_not_surjective :
    ¬ Function.Surjective IntPairs.ofNat :=
  natIntPairsExtension.not_surjective_of_missed
    natIntPairsExtension_missed

/-! ## Constructed `Q`: localization pairs quotient (not host `Rat`)

Evidence class: CONSTRUCTED + universal. The carrier is built here
as pairs `(a, b)` of host integers with `b ≠ 0`, modulo
`(a,b) ~ (c,d) ↔ a * d = c * b`, with commutative ring structure,
the localization universal property proved from the construction,
and an explicit identification with host `Rat` (IMPORTED)
afterwards. Host `Int` is used as the base ring (itself
constructed as `IntPairs` above and identified with host `Int`;
the pairs here are over host `Int` for arithmetic convenience —
transporting the base to `IntPairs` along the identification is a
named obligation, `Q-BASE-TRANSPORT`, not claimed). Host `Rat`
operations are not used in the carrier, ring laws, or universal
property. The host instance `ratLocalization` above remains as
IMPORTED-host evidence. -/

/-- Pairs of integers with nonzero denominator. -/
abbrev RatPair : Type := { p : Int × Int // p.2 ≠ 0 }

/-- The equivalence relation on localization pairs:
`(a,b) ~ (c,d)` iff `a * d = c * b`. -/
def ratPairSetoid : Setoid RatPair where
  r p q := p.1.1 * q.1.2 = q.1.1 * p.1.2
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun {p q r} h₁ h₂ => by
    -- transitivity: cancel the middle denominator (nonzero)
    have hq : q.1.2 ≠ 0 := q.2
    have h₁' : p.1.1 * q.1.2 = q.1.1 * p.1.2 := h₁
    have h₂' : q.1.1 * r.1.2 = r.1.1 * q.1.2 := h₂
    show p.1.1 * r.1.2 = r.1.1 * p.1.2
    apply Int.eq_of_mul_eq_mul_right hq
    grind⟩

/-- CONSTRUCTED rationals: localization pairs modulo cross
multiplication. Not host `Rat`. -/
abbrev RatPairs : Type := Quotient ratPairSetoid

/-- Class of the pair `(a, b)`, `b ≠ 0`: the formal fraction. -/
def RatPairs.mk (a b : Int) (hb : b ≠ 0) : RatPairs :=
  Quotient.mk ratPairSetoid ⟨(a, b), hb⟩

/-- Equality of classes is the cross equation. -/
theorem RatPairs.mk_eq_mk {a b c d : Int} {hb : b ≠ 0}
    {hd : d ≠ 0} :
    RatPairs.mk a b hb = RatPairs.mk c d hd ↔ a * d = c * b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Addition of formal fractions:
`(a,b) + (c,d) = (a*d + c*b, b*d)`. -/
def RatPairs.add (x y : RatPairs) : RatPairs :=
  Quotient.lift₂
    (fun p q => RatPairs.mk (p.1.1 * q.1.2 + q.1.1 * p.1.2)
      (p.1.2 * q.1.2) (Int.mul_ne_zero p.2 q.2))
    (by
      intro p q p' q' hp hq
      apply Quotient.sound
      show (p.1.1 * q.1.2 + q.1.1 * p.1.2) * (p'.1.2 * q'.1.2) =
        (p'.1.1 * q'.1.2 + q'.1.1 * p'.1.2) * (p.1.2 * q.1.2)
      have hp' : p.1.1 * p'.1.2 = p'.1.1 * p.1.2 := hp
      have hq' : q.1.1 * q'.1.2 = q'.1.1 * q.1.2 := hq
      grind) x y

theorem RatPairs.add_mk {a b c d : Int} (hb : b ≠ 0) (hd : d ≠ 0) :
    RatPairs.add (RatPairs.mk a b hb) (RatPairs.mk c d hd) =
      RatPairs.mk (a * d + c * b) (b * d) (Int.mul_ne_zero hb hd) :=
  rfl

/-- Multiplication of formal fractions, componentwise. -/
def RatPairs.mul (x y : RatPairs) : RatPairs :=
  Quotient.lift₂
    (fun p q => RatPairs.mk (p.1.1 * q.1.1) (p.1.2 * q.1.2)
      (Int.mul_ne_zero p.2 q.2))
    (by
      intro p q p' q' hp hq
      apply Quotient.sound
      show (p.1.1 * q.1.1) * (p'.1.2 * q'.1.2) =
        (p'.1.1 * q'.1.1) * (p.1.2 * q.1.2)
      have hp' : p.1.1 * p'.1.2 = p'.1.1 * p.1.2 := hp
      have hq' : q.1.1 * q'.1.2 = q'.1.1 * q.1.2 := hq
      grind) x y

theorem RatPairs.mul_mk {a b c d : Int} (hb : b ≠ 0) (hd : d ≠ 0) :
    RatPairs.mul (RatPairs.mk a b hb) (RatPairs.mk c d hd) =
      RatPairs.mk (a * c) (b * d) (Int.mul_ne_zero hb hd) := rfl

/-- Negation of a formal fraction. -/
def RatPairs.neg (x : RatPairs) : RatPairs :=
  Quotient.lift (fun p => RatPairs.mk (-p.1.1) p.1.2 p.2)
    (by
      intro p q hpq
      apply Quotient.sound
      show (-p.1.1) * q.1.2 = (-q.1.1) * p.1.2
      have h : p.1.1 * q.1.2 = q.1.1 * p.1.2 := hpq
      grind) x

theorem RatPairs.neg_mk {a b : Int} (hb : b ≠ 0) :
    RatPairs.neg (RatPairs.mk a b hb) = RatPairs.mk (-a) b hb := rfl

/-- Zero formal fraction. -/
def RatPairs.zero : RatPairs := RatPairs.mk 0 1 (by decide)

/-- One formal fraction. -/
def RatPairs.one : RatPairs := RatPairs.mk 1 1 (by decide)

/-- The unit `Int → RatPairs`, `n ↦ [(n, 1)]`. -/
def RatPairs.ofInt (n : Int) : RatPairs :=
  RatPairs.mk n 1 (by decide)

/-- CONSTRUCTED commutative ring structure on `RatPairs`. Laws
are checked on representatives via cross equations; only host
`Int` arithmetic is used.

holds_on Terms: the quotient construction above; host `Int`
arithmetic (IMPORTED, identified with constructed `IntPairs`
above).
Does NOT establish: identification with host `Rat` (separate,
`ratPairsToRat` below), field structure (inverses of nonzero
classes are not packaged here), or order. -/
def ratPairsRing : CommRing RatPairs where
  zero := RatPairs.zero
  one := RatPairs.one
  add := RatPairs.add
  mul := RatPairs.mul
  neg := RatPairs.neg
  add_comm x y := by
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨⟨a, b⟩, hb⟩ := p
        obtain ⟨⟨c, d⟩, hd⟩ := q
        show RatPairs.mk (a * d + c * b) (b * d) _ =
          RatPairs.mk (c * b + a * d) (d * b) _
        rw [RatPairs.mk_eq_mk]
        grind
  add_assoc x y z := by
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        induction z using Quotient.inductionOn with
        | _ r =>
          obtain ⟨⟨a, b⟩, hb⟩ := p
          obtain ⟨⟨c, d⟩, hd⟩ := q
          obtain ⟨⟨e, f⟩, hf⟩ := r
          show RatPairs.mk ((a * d + c * b) * f + e * (b * d))
              (b * d * f) _ =
            RatPairs.mk (a * (d * f) + (c * f + e * d) * b)
              (b * (d * f)) _
          rw [RatPairs.mk_eq_mk]
          grind
  add_zero x := by
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨⟨a, b⟩, hb⟩ := p
      show RatPairs.mk (a * 1 + 0 * b) (b * 1) _ = RatPairs.mk a b hb
      rw [RatPairs.mk_eq_mk]
      grind
  add_neg_cancel x := by
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨⟨a, b⟩, hb⟩ := p
      show RatPairs.mk (a * b + -a * b) (b * b) _ =
        RatPairs.mk 0 1 _
      rw [RatPairs.mk_eq_mk]
      grind
  mul_comm x y := by
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨⟨a, b⟩, hb⟩ := p
        obtain ⟨⟨c, d⟩, hd⟩ := q
        show RatPairs.mk (a * c) (b * d) _ = RatPairs.mk (c * a) (d * b) _
        rw [RatPairs.mk_eq_mk]
        grind
  mul_assoc x y z := by
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        induction z using Quotient.inductionOn with
        | _ r =>
          obtain ⟨⟨a, b⟩, hb⟩ := p
          obtain ⟨⟨c, d⟩, hd⟩ := q
          obtain ⟨⟨e, f⟩, hf⟩ := r
          show RatPairs.mk (a * c * e) (b * d * f) _ =
            RatPairs.mk (a * (c * e)) (b * (d * f)) _
          rw [RatPairs.mk_eq_mk]
          grind
  mul_one x := by
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨⟨a, b⟩, hb⟩ := p
      show RatPairs.mk (a * 1) (b * 1) _ = RatPairs.mk a b hb
      rw [RatPairs.mk_eq_mk]
      grind
  add_mul x y z := by
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        induction z using Quotient.inductionOn with
        | _ r =>
          obtain ⟨⟨a, b⟩, hb⟩ := p
          obtain ⟨⟨c, d⟩, hd⟩ := q
          obtain ⟨⟨e, f⟩, hf⟩ := r
          show RatPairs.mk ((a * d + c * b) * e) (b * d * f) _ =
            RatPairs.mk ((a * e) * (d * f) + (c * e) * (b * f))
              (b * f * (d * f)) _
          rw [RatPairs.mk_eq_mk]
          grind

/-- The unit `Int → RatPairs` is a ring hom. -/
def ratPairsOfIntHom : RingHom commRingInt ratPairsRing where
  toFun := RatPairs.ofInt
  map_one := rfl
  map_add a b := by
    show RatPairs.mk (a + b) 1 _ =
      RatPairs.mk (a * 1 + b * 1) (1 * 1) _
    rw [RatPairs.mk_eq_mk]
    grind
  map_mul a b := by
    show RatPairs.mk (a * b) 1 _ = RatPairs.mk (a * b) (1 * 1) _
    rw [RatPairs.mk_eq_mk]
    grind

/-- A ring hom out of `RatPairs` inverts the image of every
nonzero integer, with inverse the image of `[(1, n)]`.

holds_on Terms: the ring laws of `RatPairs` and of the target. -/
theorem ringHom_ratPairs_inv_mul {R : Type} {rR : CommRing R}
    (ψ : RingHom ratPairsRing rR) {n : Int} (hn : n ≠ 0) :
    rR.mul (ψ.toFun (RatPairs.ofInt n))
      (ψ.toFun (RatPairs.mk 1 n hn)) = rR.one := by
  calc rR.mul (ψ.toFun (RatPairs.ofInt n))
        (ψ.toFun (RatPairs.mk 1 n hn))
      = ψ.toFun (RatPairs.mul (RatPairs.ofInt n)
          (RatPairs.mk 1 n hn)) := (ψ.map_mul _ _).symm
    _ = ψ.toFun RatPairs.one := by
        congr 1
        show RatPairs.mk (n * 1) (1 * n) _ = RatPairs.mk 1 1 _
        rw [RatPairs.mk_eq_mk]
        grind
    _ = rR.one := ψ.map_one

/-- Localization universal property of the CONSTRUCTED
`RatPairs`, data form: given a commutative ring `R`, a ring hom
`φ : Int → R`, and chosen inverses `inv n` of `φ n` for `n ≠ 0`,
there is a unique (pointwise) ring hom `RatPairs → R` extending
`φ` along `RatPairs.ofInt`. Proved from the construction; host
`Rat` is not used.

holds_on Terms: the pairs-quotient construction, host `Int`
arithmetic, the ring laws of `R`, and the inverse data. The
extension is defined directly (no selection from existence);
uniqueness is pointwise. Axiom footprint nevertheless includes
classical choice through `grind`/core lemma proofs, as
`#print axioms` shows.
Does NOT establish: identification with host `Rat` (below), the
existence-of-inverses form without chosen data, or transport of
the base from host `Int` to constructed `IntPairs` (named
obligation `Q-BASE-TRANSPORT`). -/
theorem ratPairs_localization_universal_data {R : Type}
    (rR : CommRing R) (φ : RingHom commRingInt rR)
    (inv : Int → R)
    (hinv : ∀ n : Int, n ≠ 0 → rR.mul (φ.toFun n) (inv n) = rR.one) :
    ∃ ψ : RingHom ratPairsRing rR,
      (∀ n : Int, ψ.toFun (RatPairs.ofInt n) = φ.toFun n) ∧
      ∀ ψ' : RingHom ratPairsRing rR,
        (∀ n : Int, ψ'.toFun (RatPairs.ofInt n) = φ.toFun n) →
        ∀ x : RatPairs, ψ'.toFun x = ψ.toFun x := by
  let ψFun : RatPairs → R := Quotient.lift
    (fun p => rR.mul (φ.toFun p.1.1) (inv p.1.2))
    (by
      intro p q hpq
      obtain ⟨⟨a, b⟩, hb⟩ := p
      obtain ⟨⟨c, d⟩, hd⟩ := q
      have h : a * d = c * b := hpq
      show rR.mul (φ.toFun a) (inv b) = rR.mul (φ.toFun c) (inv d)
      apply rR.div_eq_div_of_cross (u := φ.toFun b) (v := φ.toFun d)
      · exact hinv b hb
      · exact hinv d hd
      · calc rR.mul (φ.toFun a) (φ.toFun d)
            = φ.toFun (a * d) := (φ.map_mul a d).symm
          _ = φ.toFun (c * b) := by rw [h]
          _ = rR.mul (φ.toFun c) (φ.toFun b) := φ.map_mul c b)
  have hψ_mk : ∀ (a b : Int) (hb : b ≠ 0),
      ψFun (RatPairs.mk a b hb) = rR.mul (φ.toFun a) (inv b) :=
    fun _ _ _ => rfl
  have inv_mul : ∀ m n : Int, m ≠ 0 → n ≠ 0 →
      inv (m * n) = rR.mul (inv m) (inv n) := by
    intro m n hm hn
    apply rR.inv_unique (u := φ.toFun (m * n))
    · exact hinv (m * n) (Int.mul_ne_zero hm hn)
    · rw [← commRingInt_mul, φ.map_mul]
      exact rR.mul_inv_mul (hinv m hm) (hinv n hn)
  have hinv_one : inv 1 = rR.one := by
    have h := hinv 1 (by decide)
    rw [← commRingInt_one, φ.map_one, rR.one_mul] at h
    exact h
  have hext : ∀ n : Int, ψFun (RatPairs.ofInt n) = φ.toFun n := by
    intro n
    show ψFun (RatPairs.mk n 1 _) = φ.toFun n
    rw [hψ_mk, hinv_one, rR.mul_one]
  refine ⟨⟨ψFun, ?_, ?_, ?_⟩, hext, ?_⟩
  · show ψFun (RatPairs.mk 1 1 _) = rR.one
    rw [hψ_mk, hinv_one, rR.mul_one, ← commRingInt_one, φ.map_one]
  · intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨⟨a, b⟩, hb⟩ := p
        obtain ⟨⟨c, d⟩, hd⟩ := q
        show ψFun (RatPairs.mk (a * d + c * b) (b * d) _) =
          rR.add (ψFun (RatPairs.mk a b hb))
            (ψFun (RatPairs.mk c d hd))
        rw [hψ_mk, hψ_mk, hψ_mk, inv_mul b d hb hd]
        have hφ : φ.toFun (a * d + c * b) =
            rR.add (rR.mul (φ.toFun a) (φ.toFun d))
              (rR.mul (φ.toFun c) (φ.toFun b)) := by
          rw [← commRingInt_add, φ.map_add, ← commRingInt_mul,
            φ.map_mul, ← commRingInt_mul, φ.map_mul]
        rw [hφ, rR.add_mul]
        congr 1
        · calc rR.mul (rR.mul (φ.toFun a) (φ.toFun d))
                (rR.mul (inv b) (inv d))
              = rR.mul (rR.mul (φ.toFun a) (inv b))
                  (rR.mul (φ.toFun d) (inv d)) :=
                rR.mul_mul_mul_comm _ _ _ _
            _ = rR.mul (φ.toFun a) (inv b) := by
                rw [hinv d hd, rR.mul_one]
        · calc rR.mul (rR.mul (φ.toFun c) (φ.toFun b))
                (rR.mul (inv b) (inv d))
              = rR.mul (rR.mul (φ.toFun c) (inv d))
                  (rR.mul (φ.toFun b) (inv b)) := by
                rw [rR.mul_comm (inv b) (inv d)]
                exact rR.mul_mul_mul_comm _ _ _ _
            _ = rR.mul (φ.toFun c) (inv d) := by
                rw [hinv b hb, rR.mul_one]
  · intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨⟨a, b⟩, hb⟩ := p
        obtain ⟨⟨c, d⟩, hd⟩ := q
        show ψFun (RatPairs.mk (a * c) (b * d) _) =
          rR.mul (ψFun (RatPairs.mk a b hb))
            (ψFun (RatPairs.mk c d hd))
        rw [hψ_mk, hψ_mk, hψ_mk, inv_mul b d hb hd,
          ← commRingInt_mul, φ.map_mul]
        exact rR.mul_mul_mul_comm _ _ _ _
  · intro ψ' hψ' x
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨⟨a, b⟩, hb⟩ := p
      have hdecomp : RatPairs.mk a b hb =
          RatPairs.mul (RatPairs.ofInt a) (RatPairs.mk 1 b hb) := by
        show RatPairs.mk a b hb = RatPairs.mk (a * 1) (1 * b) _
        rw [RatPairs.mk_eq_mk]
        grind
      have hinv' : ψ'.toFun (RatPairs.mk 1 b hb) = inv b :=
        rR.inv_unique (u := φ.toFun b)
          (by
            rw [← hψ' b]
            exact ringHom_ratPairs_inv_mul ψ' hb)
          (hinv b hb)
      show ψ'.toFun (RatPairs.mk a b hb) = ψFun (RatPairs.mk a b hb)
      calc ψ'.toFun (RatPairs.mk a b hb)
          = rR.mul (ψ'.toFun (RatPairs.ofInt a))
              (ψ'.toFun (RatPairs.mk 1 b hb)) := by
            have hmul : ∀ x y : RatPairs,
                ψ'.toFun (RatPairs.mul x y) =
                  rR.mul (ψ'.toFun x) (ψ'.toFun y) :=
              fun x y => ψ'.map_mul x y
            rw [hdecomp, hmul]
        _ = rR.mul (φ.toFun a) (inv b) := by rw [hψ' a, hinv']
        _ = ψFun (RatPairs.mk a b hb) := (hψ_mk a b hb).symm

/-- Forget for constructed localization: restrict a ring hom
`RatPairs → Y` along `Int → RatPairs`, reading inverse data off
the hom (junk value at `0`, where no inverse is required). -/
def ratPairsLocalizationRestrict (Y : BundledCommRing)
    (ψ : RingHom ratPairsRing Y.2) : RatLocalizationData Y where
  φ := ringHomComp ψ ratPairsOfIntHom
  inv n := if hn : n ≠ 0 then ψ.toFun (RatPairs.mk 1 n hn)
    else Y.2.zero
  hinv n hn := by
    show Y.2.mul (ψ.toFun (RatPairs.ofInt n))
      (if hn' : n ≠ 0 then ψ.toFun (RatPairs.mk 1 n hn')
        else Y.2.zero) = Y.2.one
    rw [dif_pos hn]
    exact ringHom_ratPairs_inv_mul ψ hn

/-- Free direction for constructed localization, via
`ratPairs_localization_universal_data`. Classical choice selects
the extension; uniqueness makes it forced pointwise.

holds_on Terms: the constructed carrier; classical choice for the
selection. -/
noncomputable def ratPairsLocalizationExtend (Y : BundledCommRing)
    (d : RatLocalizationData Y) : RingHom ratPairsRing Y.2 :=
  (ratPairs_localization_universal_data Y.2 d.φ d.inv d.hinv).choose

/-- CONSTRUCTED localization as a `UniversalExtension`: the
completion object is `RatPairs` (built here), not host `Rat`.
Ring homs out of `RatPairs` correspond, naturally in the
bundled-ring target under ring homs, to ring homs out of `Int`
with chosen inverses of nonzero integers.

holds_on Terms: `ratPairs_localization_universal_data`;
classical choice in `ratPairsLocalizationExtend`.
Does NOT establish: identification with host `Rat` as part of the
instance (that is `ratPairsToRat`/`ratToRatPairs` below), a
localization functor on all rings, or base transport to
constructed `IntPairs` (obligation `Q-BASE-TRANSPORT`). -/
noncomputable def ratPairsLocalization : UniversalExtension where
  Target := BundledCommRing
  BaseData := RatLocalizationData
  UpperData Y := RingHom ratPairsRing Y.2
  BaseEq _ d d' := (∀ n, d.φ.toFun n = d'.φ.toFun n) ∧
    ∀ n, n ≠ 0 → d.inv n = d'.inv n
  UpperEq _ ψ ψ' := ∀ x, ψ.toFun x = ψ'.toFun x
  baseEq_refl _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  baseEq_symm _ _ _ h :=
    ⟨fun n => (h.1 n).symm, fun n hn => (h.2 n hn).symm⟩
  baseEq_trans _ _ _ _ h₁ h₂ :=
    ⟨fun n => (h₁.1 n).trans (h₂.1 n),
     fun n hn => (h₁.2 n hn).trans (h₂.2 n hn)⟩
  upperEq_refl _ _ _ := rfl
  upperEq_symm _ _ _ h x := (h x).symm
  upperEq_trans _ _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  TargetHom Y Z := RingHom Y.2 Z.2
  homId Y := ringHomId Y.2
  homComp s t := ringHomComp s t
  pushBase {Y Z} t d :=
    { φ := ringHomComp t d.φ
      inv := fun n => t.toFun (d.inv n)
      hinv := fun n hn => by
        show Z.2.mul (t.toFun (d.φ.toFun n)) (t.toFun (d.inv n)) =
          Z.2.one
        rw [← t.map_mul, d.hinv n hn, t.map_one] }
  pushUpper t ψ := ringHomComp t ψ
  restrict := ratPairsLocalizationRestrict
  extend := ratPairsLocalizationExtend
  restrict_congr _ _ _ h :=
    ⟨fun n => h (RatPairs.ofInt n), fun n hn => by
      show (if hn' : n ≠ 0 then _ else _) =
        (if hn' : n ≠ 0 then _ else _)
      rw [dif_pos hn, dif_pos hn]
      exact h (RatPairs.mk 1 n hn)⟩
  extend_congr Y {d d'} h x :=
    (ratPairs_localization_universal_data Y.2 d'.φ d'.inv
      d'.hinv).choose_spec.2 (ratPairsLocalizationExtend Y d)
      (fun n => by
        show (ratPairs_localization_universal_data Y.2 d.φ d.inv
          d.hinv).choose.toFun (RatPairs.ofInt n) = d'.φ.toFun n
        rw [(ratPairs_localization_universal_data Y.2 d.φ d.inv
          d.hinv).choose_spec.1 n]
        exact h.1 n) x
  pushBase_congr t _ _ h :=
    ⟨fun n => congrArg t.toFun (h.1 n),
     fun n hn => congrArg t.toFun (h.2 n hn)⟩
  pushUpper_congr t _ _ h x := congrArg t.toFun (h x)
  restrict_extend Y d :=
    ⟨fun n => (ratPairs_localization_universal_data Y.2 d.φ d.inv
        d.hinv).choose_spec.1 n,
     fun n hn => by
       show (if hn' : n ≠ 0 then
           (ratPairs_localization_universal_data Y.2 d.φ d.inv
             d.hinv).choose.toFun (RatPairs.mk 1 n hn')
         else Y.2.zero) = d.inv n
       rw [dif_pos hn]
       apply Y.2.inv_unique (u := d.φ.toFun n) _ (d.hinv n hn)
       rw [← (ratPairs_localization_universal_data Y.2 d.φ d.inv
         d.hinv).choose_spec.1 n]
       exact ringHom_ratPairs_inv_mul _ hn⟩
  extend_restrict Y ψ x :=
    ((ratPairs_localization_universal_data Y.2
      (ratPairsLocalizationRestrict Y ψ).φ
      (ratPairsLocalizationRestrict Y ψ).inv
      (ratPairsLocalizationRestrict Y ψ).hinv).choose_spec.2 ψ
      (fun _ => rfl) x).symm
  restrict_natural {Y Z} t ψ :=
    ⟨fun _ => rfl, fun n hn => by
      show (if hn' : n ≠ 0 then
            (ringHomComp t ψ).toFun (RatPairs.mk 1 n hn')
          else Z.2.zero) =
        t.toFun (if hn' : n ≠ 0 then
            ψ.toFun (RatPairs.mk 1 n hn') else Y.2.zero)
      rw [dif_pos hn, dif_pos hn]
      rfl⟩
  pushBase_id _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  pushBase_comp _ _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  pushUpper_id _ _ _ := rfl
  pushUpper_comp _ _ _ _ := rfl

/-- Identification of the constructed carrier with host `Rat`
(IMPORTED): `[(a,b)] ↦ a /. b`. This map is where host `Rat`
enters; the construction above does not use it. -/
def ratPairsToRat : RatPairs → Rat :=
  Quotient.lift (fun p => p.1.1 /. p.1.2)
    (by
      intro p q hpq
      have h : p.1.1 * q.1.2 = q.1.1 * p.1.2 := hpq
      exact (Rat.divInt_eq_divInt_iff p.2 q.2).mpr h)

theorem ratPairsToRat_mk {a b : Int} (hb : b ≠ 0) :
    ratPairsToRat (RatPairs.mk a b hb) = a /. b := rfl

/-- Inverse identification: host `Rat` (IMPORTED) into the
constructed carrier, via numerator/denominator. -/
def ratToRatPairs (q : Rat) : RatPairs :=
  RatPairs.mk q.num (q.den : Int)
    (by
      intro h
      apply Rat.den_nz q
      exact Int.ofNat_inj.mp h)

/-- The identification is a bijection, constructed-to-host
direction. -/
theorem ratToRatPairs_ratPairsToRat (x : RatPairs) :
    ratToRatPairs (ratPairsToRat x) = x := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨⟨a, b⟩, hb⟩ := p
    have hden : ((a /. b).den : Int) ≠ 0 := by
      intro h
      apply Rat.den_nz (a /. b)
      exact Int.ofNat_inj.mp h
    have h1 : (a /. b).num /. ((a /. b).den : Int) = a /. b :=
      Rat.num_divInt_den (a /. b)
    refine Quotient.sound ?_
    show (a /. b).num * b = a * ((a /. b).den : Int)
    exact (Rat.divInt_eq_divInt_iff hden hb).mp h1

/-- The identification is a bijection, host-to-constructed
direction. -/
theorem ratPairsToRat_ratToRatPairs (q : Rat) :
    ratPairsToRat (ratToRatPairs q) = q :=
  Rat.num_divInt_den q

/-- The identification preserves addition. -/
theorem ratPairsToRat_add (x y : RatPairs) :
    ratPairsToRat (RatPairs.add x y) =
      ratPairsToRat x + ratPairsToRat y := by
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q =>
      obtain ⟨⟨a, b⟩, hb⟩ := p
      obtain ⟨⟨c, d⟩, hd⟩ := q
      show (a * d + c * b) /. (b * d) = a /. b + c /. d
      exact (Rat.divInt_add_divInt a c hb hd).symm

/-- The identification preserves multiplication. -/
theorem ratPairsToRat_mul (x y : RatPairs) :
    ratPairsToRat (RatPairs.mul x y) =
      ratPairsToRat x * ratPairsToRat y := by
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q =>
      obtain ⟨⟨a, b⟩, hb⟩ := p
      obtain ⟨⟨c, d⟩, hd⟩ := q
      show (a * c) /. (b * d) = (a /. b) * (c /. d)
      exact (Rat.divInt_mul_divInt a c).symm

/-- The unit of constructed localization as a bare extension. -/
def intRatPairsExtension : Extension Int RatPairs where
  η := RatPairs.ofInt

/-- `[(1,2)]` (the constructed `1/2`) is missed by
`Int → RatPairs`: the constructed localization genuinely adjoins,
with no host `Rat` involved. -/
theorem intRatPairsExtension_missed :
    intRatPairsExtension.Missed
      (RatPairs.mk 1 2 (by decide)) := by
  intro n hn
  have h : RatPairs.mk n 1 (by decide) =
      RatPairs.mk 1 2 (by decide) := hn
  rw [RatPairs.mk_eq_mk] at h
  omega

/-- `Int → RatPairs` is not surjective. -/
theorem ratPairs_ofInt_not_surjective :
    ¬ Function.Surjective RatPairs.ofInt :=
  intRatPairsExtension.not_surjective_of_missed
    intRatPairsExtension_missed

/-! ## Constructed NNO carrier (not host `Nat`)

Evidence class: CONSTRUCTED + universal (initiality). `NatC` is an
inductive type defined here; its recursor and uniqueness are
proved by induction on `NatC`. Host `Nat` (`natNNO`,
`natNNOInitial` above) remains IMPORTED-host evidence; the
identification `NatC ≃ Nat` is proved afterwards and is where
host `Nat` enters. -/

/-- CONSTRUCTED natural numbers: an inductive type defined here,
not host `Nat`. -/
inductive NatC where
  | zero : NatC
  | succ : NatC → NatC

/-- Recursor on the constructed carrier, by pattern matching. -/
def NatC.iter {X : Type} (x0 : X) (step : X → X) : NatC → X
  | NatC.zero => x0
  | NatC.succ n => step (NatC.iter x0 step n)

/-- The constructed carrier is a natural number object:
recursor, computation rules, pointwise uniqueness by induction on
`NatC`. No host `Nat` is used.

holds_on Terms: the inductive definition of `NatC`.
Does NOT establish: identification with host `Nat` (below). -/
def natCNNO : NNO where
  N := NatC
  z := NatC.zero
  s := NatC.succ
  iter := NatC.iter
  iter_z _ _ := rfl
  iter_s _ _ _ := rfl
  iter_unique x0 step f hz hs n := by
    induction n with
    | zero => exact hz
    | succ k ih =>
      show f (NatC.succ k) = step (NatC.iter x0 step k)
      rw [hs k, ih]

/-- CONSTRUCTED NNO initiality as a `UniversalExtension` (trivial
base data, as with `natNNOInitial`): lawful maps `NatC → Y`
correspond uniquely to the base datum, naturally in the pointed-
endomap target. The completion/initial object is the constructed
carrier `NatC`, not host `Nat`.

holds_on Terms: `natCNNO`.
Does NOT establish: an adjunction with varying source (named
obligation `NNO-ADJUNCTION`), or identification with host `Nat`
as part of the instance (below). -/
def natCInitial : UniversalExtension where
  Target := PointedEndomap
  BaseData _ := PUnit
  UpperData Y := { f : NatC → Y.X //
    f NatC.zero = Y.point ∧
    ∀ n, f (NatC.succ n) = Y.step (f n) }
  BaseEq _ _ _ := True
  UpperEq _ u u' := ∀ n, u.1 n = u'.1 n
  baseEq_refl _ _ := True.intro
  baseEq_symm _ _ _ _ := True.intro
  baseEq_trans _ _ _ _ _ _ := True.intro
  upperEq_refl _ _ _ := rfl
  upperEq_symm _ _ _ h n := (h n).symm
  upperEq_trans _ _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  TargetHom := PointedEndomapHom
  homId := pointedEndomapHomId
  homComp s t := pointedEndomapHomComp s t
  pushBase _ _ := PUnit.unit
  pushUpper {Y Z} t u :=
    ⟨t.toFun ∘ u.1, by
      show t.toFun (u.1 NatC.zero) = Z.point
      rw [u.2.1, t.map_point],
     fun n => by
       show t.toFun (u.1 (NatC.succ n)) = Z.step (t.toFun (u.1 n))
       rw [u.2.2, t.map_step]⟩
  restrict _ _ := PUnit.unit
  extend Y _ := ⟨NatC.iter Y.point Y.step, rfl, fun _ => rfl⟩
  restrict_congr _ _ _ _ := True.intro
  extend_congr Y _ _ _ n := rfl
  pushBase_congr _ _ _ _ := True.intro
  pushUpper_congr t _ _ h n := congrArg t.toFun (h n)
  restrict_extend _ _ := True.intro
  extend_restrict Y u n :=
    (natCNNO.iter_unique Y.point Y.step u.1 u.2.1 u.2.2 n).symm
  restrict_natural _ _ := True.intro
  pushBase_id _ _ := True.intro
  pushBase_comp _ _ _ := True.intro
  pushUpper_id _ _ _ := rfl
  pushUpper_comp _ _ _ _ := rfl

/-- Identification of the constructed carrier with host `Nat`
(IMPORTED), constructed-to-host direction. -/
def NatC.toNat : NatC → Nat
  | NatC.zero => 0
  | NatC.succ n => Nat.succ (NatC.toNat n)

/-- Identification, host-to-constructed direction. -/
def Nat.toNatC : Nat → NatC
  | 0 => NatC.zero
  | n + 1 => NatC.succ (Nat.toNatC n)

/-- The identification is a bijection, constructed-to-host
round trip. -/
theorem Nat.toNatC_toNat (n : NatC) : Nat.toNatC n.toNat = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show NatC.succ (Nat.toNatC k.toNat) = NatC.succ k
    rw [ih]

/-- The identification is a bijection, host-to-constructed
round trip. -/
theorem NatC.toNat_toNatC (n : Nat) : (Nat.toNatC n).toNat = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show Nat.succ (Nat.toNatC k).toNat = Nat.succ k
    rw [ih]

end AlephMonster.Arithmetic
