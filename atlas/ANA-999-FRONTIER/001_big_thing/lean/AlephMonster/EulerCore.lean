/-
EulerCore.lean — ALEPH-LIFT-FORGET Cycles 1–2: adjoining `i`, and the
priced Euler term.

Step 3 of the tower: `Rat` has no square root of `-1`
(`Arithmetic.rat_no_sqrt_neg_one`); adjoining one gives
`QGauss = Rat × Rat` with `(a,b)*(c,d) = (a*c - b*d, a*d + b*c)`,
a commutative ring in fact a field, with `i = (0,1)`, `i*i = -1`,
and the universal property: ring homs out of `QGauss` are ring homs
out of `Rat` plus a chosen square root of `-1`.

The Euler content is a priced Term, not a derivation: an
`EulerTerm` is a commutative ring with an exponential satisfying
`exp_zero`, `exp_add`, `exp iPi = -1`, and `-1 ≠ 1`. The hypotheses
are non-vacuous (a parity-exponential model is given), they imply
`exp (iPi + iPi) = 1` and `exp iPi ≠ 1`, and the scalar identity
`(-1) • 1 + 1 = 0` transports into the scalar line of any
(non-associative, non-commutative) unital algebra. What is NOT paid:
analytic `exp`, `π`, convergence, completeness, `ℂ`. The model
exponential is a parity character, not the analytic exponential;
identifying `iPi` with `i * π` and `exp` with the analytic
exponential are analytic Terms this project does not import.
Remark (labelled, not proved here): no `EulerTerm` exists with
carrier `QGauss` itself, because `exp iPi = exp (iPi/4)^4` would
make `-1` a fourth power in `QGauss`, and `z^4 = -1` has no
solution there (`z^2 = ±i`, and `±i` is not a square in `QGauss`).
The analytic exponential escapes this by completeness of `ℂ`,
which is exactly the unpaid Term.

holds_on Terms: host `Rat` (IMPORTED) for `QGauss`; the
`EulerTerm` fields for Euler statements.
Domain/codomain: `QGauss`, abstract commutative rings, abstract
unital algebras as stated.
Does NOT establish: Euler's identity for analytic objects, `ℂ`,
`π`, or any selection result. Exact `Rat` only; no floats.
AuthorityEffect: None.
-/

import AlephMonster.Engine
import AlephMonster.Arithmetic
import AlephMonster.Unit
import AlephMonster.UniversalLift

namespace AlephMonster.EulerCore

open AlephMonster.Engine
open AlephMonster.Arithmetic
open AlephMonster.UniversalLift

/-! ## `QGauss`: adjoining a square root of `-1` to `Rat` -/

/-- The Gaussian rationals as pairs, with the usual operations.
Defined directly (no quotient): `(a, b)` is `a + b*i`.

holds_on Terms: host `Rat` (IMPORTED); definition. -/
def QGauss : Type := Rat × Rat

namespace QGauss

/-- Zero of `QGauss`. -/
def zero : QGauss := (0, 0)

/-- One of `QGauss`. -/
def one : QGauss := (1, 0)

/-- The adjoined square root of `-1`: `i = (0, 1)`. -/
def i : QGauss := (0, 1)

/-- Addition in `QGauss`, componentwise. -/
def add (x y : QGauss) : QGauss := (x.1 + y.1, x.2 + y.2)

/-- Multiplication in `QGauss`: `(a,b)*(c,d) = (a*c - b*d, a*d + b*c)`. -/
def mul (x y : QGauss) : QGauss :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Negation in `QGauss`, componentwise. -/
def neg (x : QGauss) : QGauss := (-x.1, -x.2)

/-- The scalar embedding `Rat → QGauss`, `a ↦ (a, 0)`. -/
def inl (a : Rat) : QGauss := (a, 0)

/-- `QGauss` is a commutative ring. Component identities are exact
`Rat` ring identities, checked by `grind`.

holds_on Terms: host `Rat` ring laws (IMPORTED).
Does NOT establish: field structure (next: inverses), order, or
completeness. -/
def commRing : CommRing QGauss where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  add_comm x y := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    refine Prod.ext ?_ ?_ <;> grind [add]
  add_assoc x y z := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    obtain ⟨e, f⟩ := z
    refine Prod.ext ?_ ?_ <;> grind [add]
  add_zero x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [add, zero]
  add_neg_cancel x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [add, neg, zero]
  mul_comm x y := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    refine Prod.ext ?_ ?_ <;> grind [mul]
  mul_assoc x y z := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    obtain ⟨e, f⟩ := z
    refine Prod.ext ?_ ?_ <;> grind [mul]
  mul_one x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [mul, one]
  add_mul x y z := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    obtain ⟨e, f⟩ := z
    refine Prod.ext ?_ ?_ <;> grind [add, mul]

/-- `i * i = -1` in `QGauss`: the adjoined element does the job
`Rat` could not (`Arithmetic.rat_no_sqrt_neg_one`).

holds_on Terms: host `Rat` (IMPORTED), exact computation.
Does NOT establish: uniqueness of the square root (`-i` also
squares to `-1`), or any analytic meaning of `i`. -/
theorem i_mul_i : mul i i = neg one := by
  refine Prod.ext ?_ ?_ <;> grind [mul, i, neg, one]

/-- `-1 ≠ 1` in `QGauss`: adjoining `i` did not collapse the
residue.

holds_on Terms: `Arithmetic.rat_neg_one_ne_one` (IMPORTED host).
Does NOT establish: nontriviality of any other extension. -/
theorem neg_one_ne_one : neg one ≠ one := by
  intro h
  have h1 : (-1 : Rat) = 1 := congrArg Prod.fst h
  exact rat_neg_one_ne_one h1

/-- `(-1) * (-1) = 1` in `QGauss`.

holds_on Terms: host `Rat` (IMPORTED), exact computation. -/
theorem neg_one_mul_neg_one : mul (neg one) (neg one) = one := by
  refine Prod.ext ?_ ?_ <;> grind [mul, neg, one]

/-- The scalar embedding is a ring hom `Rat → QGauss`.

holds_on Terms: host `Rat` (IMPORTED).
Does NOT establish: surjectivity (false; `i` is missed). -/
def inlHom : RingHom commRingRat commRing where
  toFun := inl
  map_one := rfl
  map_add a b := by
    show inl (a + b) = add (inl a) (inl b)
    refine Prod.ext ?_ ?_ <;> grind [inl, add]
  map_mul a b := by
    show inl (a * b) = mul (inl a) (inl b)
    refine Prod.ext ?_ ?_ <;> grind [inl, mul]

/-- Engine instance: the scalar embedding collapses nothing; its
residual is empty.

holds_on Terms: definition of `inl`.
Does NOT establish: surjectivity. -/
theorem residual_inl_empty (a b : Rat) : ¬ Residual inl a b :=
  fun h => h.2 (congrArg Prod.fst h.1)

/-- Engine instance: forgetting the imaginary part has residual
pair `(i, -i)`, so the imaginary-part datum does not factor
through the real part (`Engine.collision_blocks_factors`).

holds_on Terms: `rat_neg_one_ne_one` (IMPORTED host).
Does NOT establish: anything about richer projections. -/
theorem snd_not_factors_fst :
    ¬ Factors (Prod.fst : QGauss → Rat) Prod.snd :=
  collision_blocks_factors (a := i) (b := neg i) rfl (by
    show (1 : Rat) ≠ -1
    exact fun h => rat_neg_one_ne_one h.symm)

/-- Squares in `Rat` are nonnegative (auxiliary; from core order
lemmas).

holds_on Terms: `Rat.mul_nonneg`, `Rat.nonneg_total` (IMPORTED). -/
theorem rat_sq_nonneg (a : Rat) : (0 : Rat) ≤ a * a := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.mul_nonneg h h
  · have he : a * a = (-a) * (-a) := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [he]
    exact Rat.mul_nonneg h h

/-- A sum of two rational squares is zero only trivially: the norm
`a*a + b*b` vanishes only at `(0,0)`. This is what makes `QGauss`
a field rather than merely a ring.

holds_on Terms: `rat_sq_nonneg`, core `Rat` order lemmas
(IMPORTED), `Arithmetic.rat_mul_ne_zero`.
Does NOT establish: anything about sums of squares in other
rings. -/
theorem rat_sum_sq_eq_zero {a b : Rat} (h : a * a + b * b = 0) :
    a = 0 ∧ b = 0 := by
  have hle : a * a ≤ a * a + b * b :=
    calc a * a = a * a + 0 := (Rat.add_zero _).symm
      _ ≤ a * a + b * b := Rat.add_le_add_left.mpr (rat_sq_nonneg b)
  have haa : a * a = 0 :=
    Rat.le_antisymm (by rw [h] at hle; exact hle) (rat_sq_nonneg a)
  have hle2 : b * b ≤ a * a + b * b :=
    calc b * b = b * b + 0 := (Rat.add_zero _).symm
      _ ≤ b * b + a * a := Rat.add_le_add_left.mpr (rat_sq_nonneg a)
      _ = a * a + b * b := Rat.add_comm _ _
  have hbb : b * b = 0 :=
    Rat.le_antisymm (by rw [h] at hle2; exact hle2) (rat_sq_nonneg b)
  constructor
  · by_cases ha : a = 0
    · exact ha
    · exact absurd haa (rat_mul_ne_zero ha ha)
  · by_cases hb : b = 0
    · exact hb
    · exact absurd hbb (rat_mul_ne_zero hb hb)

/-- The field inverse on `QGauss` (junk value at zero, as usual):
`(a,b)⁻¹ = (a/(a²+b²), -b/(a²+b²))`.

holds_on Terms: host `Rat` division (IMPORTED); definition.
Does NOT establish: anything at `zero` (the value there is
unconstrained convention). -/
def inv (x : QGauss) : QGauss :=
  (x.1 / (x.1 * x.1 + x.2 * x.2), -x.2 / (x.1 * x.1 + x.2 * x.2))

/-- Every nonzero element of `QGauss` has a multiplicative inverse:
`QGauss` is a field (in the concrete sense stated; no `Field`
class is imported).

holds_on Terms: `rat_sum_sq_eq_zero`, host `Rat` field identities
checked by `grind` (IMPORTED).
Does NOT establish: order, completeness, or algebraic closure
(`QGauss` is not algebraically closed; e.g. `x² = i` has no
solution, cf. the header remark). -/
theorem mul_inv_cancel {x : QGauss} (hx : x ≠ zero) :
    mul x (inv x) = one := by
  obtain ⟨a, b⟩ := x
  have hd : a * a + b * b ≠ 0 := by
    intro h
    obtain ⟨ha, hb⟩ := rat_sum_sq_eq_zero h
    apply hx
    refine Prod.ext ?_ ?_ <;> simp [zero, ha, hb]
  refine Prod.ext ?_ ?_ <;> grind [mul, inv, one]

/-- `QGauss` has no zero divisors (from the field inverse).

holds_on Terms: `mul_inv_cancel`, ring laws.
Does NOT establish: anything about zero divisors in general
algebras. -/
theorem mul_eq_zero {x y : QGauss} (h : mul x y = zero) :
    x = zero ∨ y = zero := by
  by_cases hx : x = zero
  · exact Or.inl hx
  · right
    have hinv' : mul (inv x) x = one := by
      have h := mul_inv_cancel hx
      rwa [show mul x (inv x) = mul (inv x) x from
        commRing.mul_comm x (inv x)] at h
    calc y = mul one y := (commRing.one_mul y).symm
      _ = mul (mul (inv x) x) y := by rw [hinv']
      _ = mul (inv x) (mul x y) := commRing.mul_assoc _ _ _
      _ = mul (inv x) zero := by rw [h]
      _ = zero := commRing.mul_zero _

/-- Every element of `QGauss` decomposes as scalar plus scalar
times `i`: `x = inl x.1 + inl x.2 * i`. The decomposition behind
the universal property.

holds_on Terms: host `Rat` (IMPORTED), exact computation.
Does NOT establish: uniqueness of the decomposition as stated
(it follows from `Prod.ext`, but is not packaged). -/
theorem eq_inl_add_inl_mul_i (x : QGauss) :
    x = add (inl x.1) (mul (inl x.2) i) := by
  obtain ⟨a, b⟩ := x
  refine Prod.ext ?_ ?_ <;> grind [add, mul, inl, i]

/-- Universal property of `QGauss`: given a commutative ring `R`,
a ring hom `φ : Rat → R`, and an element `j : R` with
`j * j = φ (-1)`, there is a unique (pointwise) ring hom
`ψ : QGauss → R` extending `φ` along `inl` and sending `i` to `j`.
Adjoining `i` is therefore determined by the choice of square root
of `-1` in the target.

holds_on Terms: the `QGauss` ring laws, `φ`'s preservation laws,
and `hj : j * j = φ (-1)`. Uniqueness is pointwise (no function
extensionality) and no choice is made in the construction; the
axiom footprint includes classical choice through core `Rat`
lemma proofs.
Does NOT establish: existence of a square root of `-1` in any
particular `R` (that is the priced input `j`), or a universal
property among fields. -/
theorem qgauss_universal {R : Type} (rR : CommRing R)
    (φ : RingHom commRingRat rR) (j : R)
    (hj : rR.mul j j = φ.toFun (-1)) :
    ∃ ψ : RingHom commRing rR,
      (∀ a : Rat, ψ.toFun (inl a) = φ.toFun a) ∧
      ψ.toFun i = j ∧
      ∀ ψ' : RingHom commRing rR,
        (∀ a : Rat, ψ'.toFun (inl a) = φ.toFun a) →
        ψ'.toFun i = j →
        ∀ x : QGauss, ψ'.toFun x = ψ.toFun x := by
  have hφneg : φ.toFun (-1) = rR.neg rR.one := by
    have h1 : (-1 : Rat) = commRingRat.neg commRingRat.one := rfl
    rw [h1, φ.map_neg, φ.map_one]
  let ψFun : QGauss → R := fun x =>
    rR.add (φ.toFun x.1) (rR.mul (φ.toFun x.2) j)
  have hψ_inl : ∀ a : Rat, ψFun (inl a) = φ.toFun a := by
    intro a
    show rR.add (φ.toFun a) (rR.mul (φ.toFun 0) j) = φ.toFun a
    rw [show φ.toFun 0 = rR.zero from φ.map_zero, rR.zero_mul,
      rR.add_zero]
  have hψ_i : ψFun i = j := by
    show rR.add (φ.toFun 0) (rR.mul (φ.toFun 1) j) = j
    rw [show φ.toFun 0 = rR.zero from φ.map_zero,
      show φ.toFun 1 = rR.one from φ.map_one, rR.one_mul,
      rR.zero_add]
  refine ⟨⟨ψFun, ?_, ?_, ?_⟩, hψ_inl, hψ_i, ?_⟩
  · -- map_one
    show ψFun one = rR.one
    have : one = inl 1 := rfl
    rw [this, hψ_inl]
    exact φ.map_one
  · -- map_add
    intro x y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    show ψFun (add (a, b) (c, d)) = rR.add (ψFun (a, b)) (ψFun (c, d))
    show rR.add (φ.toFun (a + c)) (rR.mul (φ.toFun (b + d)) j) =
      rR.add (rR.add (φ.toFun a) (rR.mul (φ.toFun b) j))
        (rR.add (φ.toFun c) (rR.mul (φ.toFun d) j))
    rw [← commRingRat_add, φ.map_add, ← commRingRat_add, φ.map_add,
      rR.add_mul]
    exact rR.add_add_add_comm _ _ _ _
  · -- map_mul
    intro x y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    show ψFun (mul (a, b) (c, d)) = rR.mul (ψFun (a, b)) (ψFun (c, d))
    show rR.add (φ.toFun (a * c - b * d))
        (rR.mul (φ.toFun (a * d + b * c)) j) =
      rR.mul (rR.add (φ.toFun a) (rR.mul (φ.toFun b) j))
        (rR.add (φ.toFun c) (rR.mul (φ.toFun d) j))
    have hsub : φ.toFun (a * c - b * d) =
        rR.add (rR.mul (φ.toFun a) (φ.toFun c))
          (rR.neg (rR.mul (φ.toFun b) (φ.toFun d))) := by
      rw [Rat.sub_eq_add_neg, ← commRingRat_add, φ.map_add,
        ← commRingRat_neg, φ.map_neg, ← commRingRat_mul, φ.map_mul,
        ← commRingRat_mul, φ.map_mul]
    have hadd : φ.toFun (a * d + b * c) =
        rR.add (rR.mul (φ.toFun a) (φ.toFun d))
          (rR.mul (φ.toFun b) (φ.toFun c)) := by
      rw [← commRingRat_add, φ.map_add, ← commRingRat_mul, φ.map_mul,
        ← commRingRat_mul, φ.map_mul]
    have hterm : rR.mul (rR.mul (φ.toFun b) j) (rR.mul (φ.toFun d) j) =
        rR.neg (rR.mul (φ.toFun b) (φ.toFun d)) := by
      calc rR.mul (rR.mul (φ.toFun b) j) (rR.mul (φ.toFun d) j)
          = rR.mul (rR.mul (φ.toFun b) (φ.toFun d)) (rR.mul j j) :=
            rR.mul_mul_mul_comm _ _ _ _
        _ = rR.mul (rR.mul (φ.toFun b) (φ.toFun d))
              (rR.neg rR.one) := by rw [hj, hφneg]
        _ = rR.neg (rR.mul (φ.toFun b) (φ.toFun d)) := by
            rw [rR.mul_neg, rR.mul_one]
    calc rR.add (φ.toFun (a * c - b * d))
          (rR.mul (φ.toFun (a * d + b * c)) j)
        = rR.add (rR.add (rR.mul (φ.toFun a) (φ.toFun c))
            (rR.neg (rR.mul (φ.toFun b) (φ.toFun d))))
            (rR.add (rR.mul (rR.mul (φ.toFun a) (φ.toFun d)) j)
              (rR.mul (rR.mul (φ.toFun b) (φ.toFun c)) j)) := by
          rw [hsub, hadd, rR.add_mul]
      _ = rR.add (rR.add (rR.mul (φ.toFun a) (φ.toFun c))
            (rR.mul (rR.mul (φ.toFun a) (φ.toFun d)) j))
            (rR.add (rR.mul (rR.mul (φ.toFun b) (φ.toFun c)) j)
              (rR.neg (rR.mul (φ.toFun b) (φ.toFun d)))) := by
          rw [rR.add_add_add_comm,
            rR.add_comm (rR.neg (rR.mul (φ.toFun b) (φ.toFun d)))
              (rR.mul (rR.mul (φ.toFun b) (φ.toFun c)) j)]
      _ = rR.mul (rR.add (φ.toFun a) (rR.mul (φ.toFun b) j))
            (rR.add (φ.toFun c) (rR.mul (φ.toFun d) j)) := by
          rw [rR.add_mul, rR.mul_add, rR.mul_add, hterm,
            show rR.mul (φ.toFun a) (rR.mul (φ.toFun d) j) =
              rR.mul (rR.mul (φ.toFun a) (φ.toFun d)) j from
              (rR.mul_assoc _ _ _).symm,
            show rR.mul (rR.mul (φ.toFun b) j) (φ.toFun c) =
              rR.mul (rR.mul (φ.toFun b) (φ.toFun c)) j from by
              rw [rR.mul_assoc, rR.mul_comm j (φ.toFun c),
                ← rR.mul_assoc]]
  · -- pointwise uniqueness
    intro ψ' hψ'_inl hψ'_i x
    calc ψ'.toFun x
        = ψ'.toFun (add (inl x.1) (mul (inl x.2) i)) :=
          congrArg ψ'.toFun (eq_inl_add_inl_mul_i x)
      _ = rR.add (ψ'.toFun (inl x.1)) (ψ'.toFun (mul (inl x.2) i)) :=
          ψ'.map_add _ _
      _ = rR.add (φ.toFun x.1) (rR.mul (φ.toFun x.2) j) := by
          congr 1
          · exact hψ'_inl x.1
          · calc ψ'.toFun (mul (inl x.2) i)
                = rR.mul (ψ'.toFun (inl x.2)) (ψ'.toFun i) :=
                  ψ'.map_mul _ _
              _ = rR.mul (φ.toFun x.2) j := by
                  rw [hψ'_inl, hψ'_i]
      _ = ψFun x := rfl

end QGauss

/-! ## `QGauss` as a unital algebra; scalar line transport

`QGauss` with componentwise scalar action is a unital algebra over
`Rat` (in fact associative and commutative, but the transport
theorems below use only the `UnitalAlgebra` laws, so they apply to
every non-associative, non-commutative unital algebra as well). Its
scalar line is exactly the image of `inl`. -/

/-- `QGauss` as a unital algebra over `Rat`.

holds_on Terms: host `Rat` ring identities (IMPORTED), `grind`
componentwise.
Does NOT establish: that the algebra laws force associativity or
commutativity in general (Unit.lean gives a countermodel). -/
def qgaussAlgebra : UnitalAlgebra QGauss where
  zero := QGauss.zero
  one := QGauss.one
  add := QGauss.add
  mul := QGauss.mul
  smul a x := (a * x.1, a * x.2)
  add_comm x y := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    refine Prod.ext ?_ ?_ <;> grind [QGauss.add]
  add_assoc x y z := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    obtain ⟨e, f⟩ := z
    refine Prod.ext ?_ ?_ <;> grind [QGauss.add]
  add_zero x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [QGauss.add, QGauss.zero]
  mul_one x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [QGauss.mul, QGauss.one]
  one_mul x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [QGauss.mul, QGauss.one]
  smul_one x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind
  smul_add_scalar a b x := by
    obtain ⟨c, d⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [QGauss.add]
  smul_zero_scalar x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_ <;> grind [QGauss.zero]
  smul_smul a b x := by
    obtain ⟨c, d⟩ := x
    refine Prod.ext ?_ ?_ <;> grind
  smul_mul_smul a b x y := by
    obtain ⟨c, d⟩ := x
    obtain ⟨e, f⟩ := y
    refine Prod.ext ?_ ?_ <;> grind [QGauss.mul]

/-- The scalar line of `qgaussAlgebra` is the image of `inl`:
`a • 1 = (a, 0)`.

holds_on Terms: definitions; exact `Rat` computation.
Does NOT establish: anything about scalar lines in other algebras
beyond the general Unit.lean theorems. -/
theorem qgauss_scalarLine_eq_inl (a : Rat) :
    qgaussAlgebra.scalarLine a = QGauss.inl a := by
  refine Prod.ext ?_ ?_ <;> grind [UnitalAlgebra.scalarLine,
    qgaussAlgebra, QGauss.inl, QGauss.one]

/-! ## The priced Euler term

An `EulerTerm` packages exactly the analytic content as hypotheses:
a commutative ring, an exponential with `exp_zero`/`exp_add`, an
element `iPi` with `exp iPi = -1`, and nontriviality `-1 ≠ 1`.
Everything derived from it is finite algebra. The analytic Terms —
that `exp` is the analytic exponential, that `iPi` is `i * π`,
convergence, completeness — are unpaid and not claimed. -/

/-- A supplied Euler datum: commutative ring `R`, exponential
`exp`, element `iPi`, with `exp 0 = 1`, `exp (x + y) = exp x * exp y`,
`exp iPi = -1`, and `-1 ≠ 1`.

holds_on Terms: all fields are the priced Terms.
Does NOT establish: that `exp` is analytic, that `iPi` involves
`π`, or that such a datum exists with `R = QGauss` (it does not;
see header remark) or `R = ℂ` (not imported). Non-vacuity is shown
by `parityEulerTerm` below. -/
structure EulerTerm where
  R : Type
  ring : CommRing R
  exp : R → R
  iPi : R
  exp_zero : exp ring.zero = ring.one
  exp_add : ∀ x y, exp (ring.add x y) = ring.mul (exp x) (exp y)
  exp_iPi : exp iPi = ring.neg ring.one
  neg_one_ne_one : ring.neg ring.one ≠ ring.one

namespace EulerTerm

variable (e : EulerTerm)

/-- `exp (iPi + iPi) = 1`: doubling the angle squares the value,
`(-1) * (-1) = 1`. Finite algebra from the priced hypotheses.

holds_on Terms: `exp_add`, `exp_iPi`, ring laws.
Does NOT establish: periodicity of any analytic exponential, or
that `iPi + iPi` is `2πi` in any analytic sense. -/
theorem exp_iPi_add_self :
    e.exp (e.ring.add e.iPi e.iPi) = e.ring.one := by
  rw [e.exp_add, e.exp_iPi]
  calc e.ring.mul (e.ring.neg e.ring.one) (e.ring.neg e.ring.one)
      = e.ring.neg (e.ring.mul e.ring.one (e.ring.neg e.ring.one)) :=
        e.ring.neg_mul _ _
    _ = e.ring.neg (e.ring.neg e.ring.one) := by rw [e.ring.one_mul]
    _ = e.ring.one := e.ring.neg_neg _

/-- `exp iPi ≠ 1`: the Euler value is genuinely `-1`, not `1`.
This is where nontriviality is consumed; without
`neg_one_ne_one` the hypotheses would be consistent with the
trivial ring and the identity would say nothing.

holds_on Terms: `exp_iPi`, `neg_one_ne_one`.
Does NOT establish: any analytic distinctness. -/
theorem exp_iPi_ne_one : e.exp e.iPi ≠ e.ring.one := by
  rw [e.exp_iPi]
  exact e.neg_one_ne_one

/-- Euler's identity inside the Euler ring: `exp iPi + 1 = 0`.

holds_on Terms: `exp_iPi`, ring laws.
Does NOT establish: the analytic identity; the content is entirely
in the priced hypotheses. -/
theorem exp_iPi_add_one_eq_zero :
    e.ring.add (e.exp e.iPi) e.ring.one = e.ring.zero := by
  rw [e.exp_iPi, e.ring.add_comm, e.ring.add_neg_cancel]

/-- Transport into the scalar line of any unital algebra: given an
`EulerTerm` (so the scalar `-1` is attained as `exp iPi` in a ring
with `-1 ≠ 1`), the identity `(-1) • 1 + 1 = 0` holds in the scalar
line of every unital algebra over `Rat`, associative or not,
commutative or not. The scalar-line identity itself is
unconditional in the algebra; the `EulerTerm` supplies that `-1`
is an exponential value, which is the Euler content.

holds_on Terms: the `EulerTerm` (for the identification
`exp iPi = -1 ≠ 1`) and the algebra laws `smul_add_scalar`,
`smul_one`, `smul_zero_scalar`.
Does NOT establish: Euler's identity itself, analytic `exp`,
convergence, `ℂ`, `π`, or `i`. The analytic content is entirely in
the priced hypothesis; this theorem is the transport step only. -/
theorem euler_transport {A : Type} (alg : UnitalAlgebra A) :
    e.exp e.iPi = e.ring.neg e.ring.one ∧
    e.ring.neg e.ring.one ≠ e.ring.one ∧
    alg.add (alg.smul (-1) alg.one) alg.one = alg.zero := by
  refine ⟨e.exp_iPi, e.neg_one_ne_one, ?_⟩
  calc alg.add (alg.smul (-1) alg.one) alg.one
      = alg.add (alg.smul (-1) alg.one) (alg.smul 1 alg.one) := by
        rw [alg.smul_one]
    _ = alg.smul (-1 + 1) alg.one :=
        (alg.smul_add_scalar (-1) 1 alg.one).symm
    _ = alg.smul 0 alg.one := by rw [Rat.neg_add_cancel]
    _ = alg.zero := alg.smul_zero_scalar alg.one

end EulerTerm

/-! ### Non-vacuity: a parity-exponential model

The `EulerTerm` hypotheses are consistent: on `R = Int × Int`,
`exp (m, n) = ((-1)^n, (-1)^n)` (parity character in the second
coordinate) satisfies `exp_zero`, `exp_add`, and
`exp (0, 1) = (-1, -1) = -1 ≠ 1`. This exponential is a parity
character, NOT the analytic exponential; the model shows the
hypotheses are not vacuous, nothing more. -/

/-- The parity sign `(-1)^n` for integers, via `n % 2`.

holds_on Terms: host `Int` (IMPORTED); definition. -/
def paritySign (n : Int) : Int := if n % 2 = 0 then 1 else -1

/-- The parity sign is multiplicative over addition:
`(-1)^(m+n) = (-1)^m * (-1)^n`.

holds_on Terms: host `Int` (IMPORTED), by `omega` case analysis on
`m % 2`, `n % 2`.
Does NOT establish: anything about analytic exponentials. -/
theorem paritySign_add (m n : Int) :
    paritySign (m + n) = paritySign m * paritySign n := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hmn : (m + n) % 2 = 0 ∨ (m + n) % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    rcases hmn with hmn | hmn <;>
    simp only [paritySign, hm, hn, hmn] <;> first | decide | omega

/-- A concrete `EulerTerm`: `R = Int × Int` with parity
exponential. Non-vacuity witness for the Euler hypotheses.

holds_on Terms: `paritySign_add`, host `Int` (IMPORTED).
Does NOT establish: that this `exp` is analytic (it is a parity
character), that `iPi = (0,1)` is `i * π`, or Euler's identity for
analytic objects. It establishes consistency of the priced
hypotheses only. -/
def parityEulerTerm : EulerTerm where
  R := Int × Int
  ring := commRingInt.prod commRingInt
  exp x := (paritySign x.2, paritySign x.2)
  iPi := (0, 1)
  exp_zero := by
    refine Prod.ext ?_ ?_ <;> simp [paritySign, commRingInt,
      CommRing.prod]
  exp_add x y := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    refine Prod.ext ?_ ?_ <;>
      simp [commRingInt, CommRing.prod, paritySign_add]
  exp_iPi := by decide
  neg_one_ne_one := by
    intro h
    have h1 : (-1 : Int) = 1 := congrArg Prod.fst h
    exact int_neg_one_ne_one h1

/-! ## Completion instance: `QGauss` adjoining `i` (UniversalLift)

Evidence class: CONSTRUCTED + universal. `QGauss = Rat × Rat` is
constructed in this file (over host `Rat`, IMPORTED; the
constructed-`Rat` transport along `Arithmetic.ratPairsToRat` is a
named obligation, `QGAUSS-BASE-TRANSPORT`, not claimed). Its
universal property `QGauss.qgauss_universal` is packaged here as a
`UniversalExtension`: structured targets are bundled commutative
rings, lawful morphisms are ring homs, base data is a ring hom
`Rat → Y` plus a chosen square root `j` of `φ (-1)`, upper data is
a ring hom `QGauss → Y`, `restrict` reads off `(ψ ∘ inl, ψ i)`,
`extend` is `qgauss_universal` selected by classical choice
(forced pointwise by uniqueness). The unit `inl` misses `i`
(`inl_not_surjective`): adjoining does not collapse, unlike
`Engine.FreeLift`.

Euler evidence class (doc check): `EulerTerm` is a CONDITIONAL
priced Term — `exp`, `iPi`, `exp iPi = -1`, `-1 ≠ 1` are
hypotheses, and everything derived is finite algebra from them.
`parityEulerTerm` is a non-vacuity model whose exponential is a
parity character, NOT the analytic exponential; analytic `exp`,
`π`, convergence, completeness, and `ℂ` remain OPEN obligations
(unpaid Terms), exactly as the file header states. No analytic
generation claim is made anywhere in this file. -/

/-- Base data for adjoining `i` into a bundled ring `Y`: a ring
hom `φ : Rat → Y` plus a chosen square root `j` of `φ (-1)`. -/
structure QGaussBaseData (Y : BundledCommRing) where
  φ : RingHom commRingRat Y.2
  j : Y.1
  hj : Y.2.mul j j = φ.toFun (-1)

/-- Forget for adjoining `i`: restrict a ring hom `QGauss → Y` to
its scalar part and the image of `i`. -/
def qgaussCompletionRestrict (Y : BundledCommRing)
    (ψ : RingHom QGauss.commRing Y.2) : QGaussBaseData Y where
  φ := ringHomComp ψ QGauss.inlHom
  j := ψ.toFun QGauss.i
  hj := by
    show Y.2.mul (ψ.toFun QGauss.i) (ψ.toFun QGauss.i) =
      ψ.toFun (QGauss.inl (-1))
    calc Y.2.mul (ψ.toFun QGauss.i) (ψ.toFun QGauss.i)
        = ψ.toFun (QGauss.commRing.mul QGauss.i QGauss.i) :=
          (ψ.map_mul _ _).symm
      _ = ψ.toFun (QGauss.inl (-1)) := by
          congr 1
          exact QGauss.i_mul_i

/-- Free direction for adjoining `i`, via `QGauss.qgauss_universal`.
Classical choice selects the extension; uniqueness makes it
forced pointwise.

holds_on Terms: `QGauss.qgauss_universal` (host `Rat` IMPORTED);
classical choice for the selection. -/
noncomputable def qgaussCompletionExtend (Y : BundledCommRing)
    (d : QGaussBaseData Y) : RingHom QGauss.commRing Y.2 :=
  (QGauss.qgauss_universal Y.2 d.φ d.j d.hj).choose

/-- `QGauss` (constructed here over IMPORTED host `Rat`) adjoining
a square root of `-1`, as a `UniversalExtension`: ring homs out
of `QGauss` correspond, naturally in the bundled-ring target
under ring homs, to ring homs out of `Rat` plus a chosen square
root of `-1`.

holds_on Terms: `QGauss.qgauss_universal`; classical choice in
`qgaussCompletionExtend`.
Does NOT establish: existence of a square root of `-1` in any
particular target (the priced input `j`), a universal property
among fields, transport of the base to constructed `RatPairs`
(obligation `QGAUSS-BASE-TRANSPORT`), or surjectivity of `inl`
(false: `inl_not_surjective`). -/
noncomputable def qgaussCompletion : UniversalExtension where
  Target := BundledCommRing
  BaseData := QGaussBaseData
  UpperData Y := RingHom QGauss.commRing Y.2
  BaseEq _ d d' := (∀ a, d.φ.toFun a = d'.φ.toFun a) ∧ d.j = d'.j
  UpperEq _ ψ ψ' := ∀ x, ψ.toFun x = ψ'.toFun x
  baseEq_refl _ _ := ⟨fun _ => rfl, rfl⟩
  baseEq_symm _ _ _ h := ⟨fun a => (h.1 a).symm, h.2.symm⟩
  baseEq_trans _ _ _ _ h₁ h₂ :=
    ⟨fun a => (h₁.1 a).trans (h₂.1 a), h₁.2.trans h₂.2⟩
  upperEq_refl _ _ _ := rfl
  upperEq_symm _ _ _ h x := (h x).symm
  upperEq_trans _ _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  TargetHom Y Z := RingHom Y.2 Z.2
  homId Y := ringHomId Y.2
  homComp s t := ringHomComp s t
  pushBase {Y Z} t d :=
    { φ := ringHomComp t d.φ
      j := t.toFun d.j
      hj := by
        show Z.2.mul (t.toFun d.j) (t.toFun d.j) =
          t.toFun (d.φ.toFun (-1))
        rw [← t.map_mul, d.hj] }
  pushUpper t ψ := ringHomComp t ψ
  restrict := qgaussCompletionRestrict
  extend := qgaussCompletionExtend
  restrict_congr _ _ _ h :=
    ⟨fun a => h (QGauss.inl a), h QGauss.i⟩
  extend_congr Y {d d'} h x :=
    (QGauss.qgauss_universal Y.2 d'.φ d'.j d'.hj).choose_spec.2.2
      (qgaussCompletionExtend Y d)
      (fun a => by
        show (QGauss.qgauss_universal Y.2 d.φ d.j d.hj).choose.toFun
            (QGauss.inl a) = d'.φ.toFun a
        rw [(QGauss.qgauss_universal Y.2 d.φ d.j
          d.hj).choose_spec.1 a]
        exact h.1 a)
      (by
        show (QGauss.qgauss_universal Y.2 d.φ d.j d.hj).choose.toFun
            QGauss.i = d'.j
        rw [(QGauss.qgauss_universal Y.2 d.φ d.j
          d.hj).choose_spec.2.1]
        exact h.2) x
  pushBase_congr t _ _ h :=
    ⟨fun a => congrArg t.toFun (h.1 a), congrArg t.toFun h.2⟩
  pushUpper_congr t _ _ h x := congrArg t.toFun (h x)
  restrict_extend Y d :=
    ⟨fun a => (QGauss.qgauss_universal Y.2 d.φ d.j
        d.hj).choose_spec.1 a,
     (QGauss.qgauss_universal Y.2 d.φ d.j d.hj).choose_spec.2.1⟩
  extend_restrict Y ψ x :=
    ((QGauss.qgauss_universal Y.2
      (qgaussCompletionRestrict Y ψ).φ
      (qgaussCompletionRestrict Y ψ).j
      (qgaussCompletionRestrict Y ψ).hj).choose_spec.2.2 ψ
      (fun _ => rfl) rfl x).symm
  restrict_natural _ _ := ⟨fun _ => rfl, rfl⟩
  pushBase_id _ _ := ⟨fun _ => rfl, rfl⟩
  pushBase_comp _ _ _ := ⟨fun _ => rfl, rfl⟩
  pushUpper_id _ _ _ := rfl
  pushUpper_comp _ _ _ _ := rfl

/-- The unit of adjoining `i` as a bare extension. -/
def ratQGaussExtension : Extension Rat QGauss where
  η := QGauss.inl

/-- `i` is missed by `inl : Rat → QGauss`: adjoining `i`
genuinely adjoins. -/
theorem ratQGaussExtension_missed_i :
    ratQGaussExtension.Missed QGauss.i := by
  intro a ha
  have h : QGauss.inl a = QGauss.i := ha
  have h2 : (0 : Rat) = 1 := congrArg Prod.snd h
  exact absurd h2 (by decide)

/-- `inl : Rat → QGauss` is not surjective: completion does not
collapse like the unrestricted `Engine.FreeLift`. -/
theorem inl_not_surjective :
    ¬ Function.Surjective QGauss.inl :=
  ratQGaussExtension.not_surjective_of_missed
    ratQGaussExtension_missed_i

end AlephMonster.EulerCore
