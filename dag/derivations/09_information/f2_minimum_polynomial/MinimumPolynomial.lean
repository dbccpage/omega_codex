import dag.derivations.«09_information».f2_interval_domain.IntervalDomain

/-!
# Local minima and Horner derivatives

The derivative and maximum rule come from the canonical F2 calculus.
The closed-interval minimum uses the existing subtype derivative.
-/
namespace F2MinimumPolynomial
open Lean.Grind Std Preorder OrderedAdd
open WitnessedDifference.LocalCalculus
open F2IntervalDomain
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

def LocalMin (f : R → R) (a : R) : Prop :=
  ∃ r, 0 < r ∧ ∀ h, mag h < r → f a ≤ f (a + h)

theorem local_min_deriv_zero {f : R → R} {a d : R}
    (hf : HasDerivAt f a d) (hm : LocalMin f a) : d = 0 := by
  obtain ⟨r, hr, hmin⟩ := hm
  have hmax : LocalMax (fun x => -f x) a :=
    ⟨r, hr, fun h hh => by
      apply OrderedAdd.neg_le_iff.mpr
      simpa only [AddCommGroup.neg_neg] using hmin h hh⟩
  exact (AddCommGroup.neg_eq_zero d).mp (local_max_deriv_zero (deriv_neg hf) hmax)

def UnitMin (f : UnitPoint R → R) (a : UnitPoint R) : Prop :=
  UnitMax (fun x => -f x) a

theorem interior_min_deriv_zero {f : UnitPoint R → R} {a : UnitPoint R} {d : R}
    (ha : 0 < a.val) (ha1 : a.val < 1) (hf : HasUnitDerivAt f a d)
    (hm : UnitMin f a) : d = 0 := by
  let g := extend f
  have he : Extends g f := extend_agrees f
  have heNeg : Extends (fun x => -g x) (fun x => -f x) := fun x => congrArg Neg.neg (he x)
  have hd : HasDerivAt g a.val d := derivative_of_extension he ha ha1 hf
  have hmax : UnitLocalMax (fun x => -g x) a.val := (max_iff_extension heNeg a).mp hm
  exact (AddCommGroup.neg_eq_zero d).mp (interior_max_deriv_zero ha ha1 (deriv_neg hd) hmax)

def polynomial : List R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * polynomial cs x

def polynomialDerivative : List R → R → R
  | [], _ => 0
  | _ :: cs, x => polynomial cs x + x * polynomialDerivative cs x

theorem polynomial_derivative (cs : List R) (a : R) :
    HasDerivAt (polynomial cs) a (polynomialDerivative cs a) := by
  induction cs with
  | nil => exact deriv_const 0 a
  | cons c cs ih =>
      simpa only [polynomial, polynomialDerivative, Semiring.one_mul, AddCommMonoid.zero_add]
        using deriv_add (deriv_const c a) (deriv_mul (deriv_id a) ih)

open WitnessedDifference.FiniteHermitianization (Q)
theorem boundary_minimum_nonstationary :
    UnitMin unitId leftEnd ∧ HasUnitDerivAt unitId leftEnd 1 ∧ (1 : Q) ≠ 0 := by
  refine ⟨⟨1, by decide, ?_⟩, id_unit_derivative leftEnd, by decide⟩
  intro x _
  change -x.val ≤ -(0 : Q)
  apply OrderedAdd.neg_le_iff.mpr
  simpa only [AddCommGroup.neg_neg] using x.property.1

end F2MinimumPolynomial

#print axioms F2MinimumPolynomial.local_min_deriv_zero
#print axioms F2MinimumPolynomial.interior_min_deriv_zero
#print axioms F2MinimumPolynomial.polynomial_derivative
#print axioms F2MinimumPolynomial.boundary_minimum_nonstationary
