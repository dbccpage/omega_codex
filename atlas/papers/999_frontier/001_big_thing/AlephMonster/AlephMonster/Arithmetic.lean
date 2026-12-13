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

namespace AlephMonster.Arithmetic

open AlephMonster.Engine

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

end AlephMonster.Arithmetic
