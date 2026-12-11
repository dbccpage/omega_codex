import Algebra.ConstructiveRationalHost

import Aleph.«0.6.3.0.0.LocalCalculus»

/-!
# Aleph.«0.6.3.0.1.ActivationScore»

AuthorityEffect: None.

Absorbed from `fm/lean/Math/WitnessedDifference/ActivationScore.lean`
(blob `d54a3397deb6513f33146dd35c65fe888abe411c`).
Declarations keep their statements and the namespace `WitnessedDifference.ActivationScore`.
Terms: the field and the two supplied functions. The rational examples use the existing constructive `Q`.
This module does not instantiate a real-valued host or an optimum for an arbitrary curve.
Init only.
-/

/-! LGGR F2: genuine local differentiation and a necessary interior condition.
The field and functions are supplied. The rational examples do not instantiate
the paper's real-valued host or establish an optimum for arbitrary curves. -/
namespace WitnessedDifference.ActivationScore
open Lean.Grind Std LocalCalculus ConstructiveOrderedField
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

def score (C D : R → R) (x : R) : R := C x*(1-D x)
def slope (C D : R → R) (a c d : R) : R := c*(1-D a)-C a*d

theorem activation_derivative {C D : R → R} {a c d : R}
    (hC : HasDerivAt C a c) (hD : HasDerivAt D a d) :
    HasDerivAt (score C D) a (slope C D a c d) := by
  change HasDerivAt (fun x => C x*(1-D x)) a (slope C D a c d)
  simpa only [score,slope,Ring.sub_eq_add_neg,AddCommMonoid.zero_add,Ring.mul_neg] using
    deriv_mul hC (deriv_sub (deriv_const 1 a) hD)

theorem activation_interior_condition {C D : R → R} {a c d : R}
    (ha : 0 < a) (ha1 : a < 1)
    (hC : HasDerivAt C a c) (hD : HasDerivAt D a d)
    (hm : UnitLocalMax (score C D) a) : c*(1-D a)=C a*d :=
  AddCommGroup.sub_eq_zero_iff.mp
    (interior_max_deriv_zero ha ha1 (activation_derivative hC hD) hm)

/- The two archived integer statements and their proof terms are retained here
as a source-bound algebraic baseline (06_activation_density.lean). These are
not evidence for differentiability. The archive itself remains unchanged. -/
namespace SourceAlgebra
def activationScore (capability defect : Int) : Int := capability*(1-defect)
def activationDerivativeExpression (capability capabilityDeriv defect defectDeriv : Int) : Int :=
  capabilityDeriv*(1-defect)-capability*defectDeriv
theorem activation_derivative_formula (capability capabilityDeriv defect defectDeriv : Int) :
    activationDerivativeExpression capability capabilityDeriv defect defectDeriv =
      capabilityDeriv*(1-defect)-capability*defectDeriv := by rfl
theorem activation_first_order_condition (capability capabilityDeriv defect defectDeriv : Int)
    (h : activationDerivativeExpression capability capabilityDeriv defect defectDeriv = 0) :
    capabilityDeriv*(1-defect)=capability*defectDeriv := by
  unfold activationDerivativeExpression at h
  exact Int.sub_eq_zero.mp h
end SourceAlgebra

open FiniteHermitianization
def mid : Q := Q.mk ⟨1,2,by decide⟩
def peak (x : Q) : Q := score (fun x => x) (fun x => x) x
def bowl (x : Q) : Q := (x-mid)*(x-mid)
def cusp (x : Q) : Q := -mag (x-mid)

theorem mid_interior : (0:Q) < mid ∧ mid < 1 := by decide
theorem peak_derivative (a : Q) : HasDerivAt peak a (1-a-a) := by
  change HasDerivAt (score (fun x => x) (fun x => x)) a (1-a-a)
  simpa only [peak,slope,Q.one_mul,Q.mul_one] using
    activation_derivative (deriv_id a) (deriv_id a)
theorem peak_gap (x : Q) : peak mid-peak x = (x-mid)*(x-mid) := by
  unfold peak score
  have he : (1:Q)=mid+mid := by decide
  rw [he]
  rat_ring
theorem peak_maximum : UnitLocalMax peak mid := by
  refine ⟨1,by decide,fun x _ _ _ => ?_⟩
  apply (Q.le_iff_sub_nonneg _ _).mpr
  rw [peak_gap]
  exact rat_square_nonnegative _
theorem peak_stationary : HasDerivAt peak mid 0 := by
  have he : (1:Q)-mid-mid=0 := by decide
  simpa only [he] using peak_derivative mid
theorem peak_balance : (1:Q)*(1-mid)=mid*1 :=
  activation_interior_condition mid_interior.1 mid_interior.2
    (deriv_id mid) (deriv_id mid) peak_maximum

theorem boundary_control : UnitLocalMax (fun x : Q => x) 1 ∧
    HasDerivAt (fun x : Q => x) 1 1 ∧ (1:Q) ≠ 0 := by
  exact ⟨⟨1,by decide,fun _ _ hx _ => hx⟩,deriv_id 1,by decide⟩
theorem bowl_stationary : HasDerivAt bowl mid 0 := by
  change HasDerivAt (fun x => (x-mid)*(x-mid)) mid 0
  have hd := deriv_sub (deriv_id mid) (deriv_const mid mid)
  have hp := deriv_mul hd hd
  simpa only [bowl,Q.sub_self,Q.mul_zero,Q.zero_mul,Q.add_zero] using hp
theorem bowl_not_maximum : ¬ UnitLocalMax bowl mid := by
  intro hm
  obtain ⟨r,hr,hh⟩ := interior_local_max mid_interior.1 mid_interior.2 hm
  let h := half r
  have hp : (0:Q) < h := half_pos hr
  have hb : mag h < r := by rw [mag_of_nonneg (Preorder.le_of_lt hp)]; exact half_lt hr
  have upper := hh h hb
  have he : mid+h-mid=h := by rat_ring
  simp only [bowl,he,Q.sub_self,Q.mul_zero] at upper
  exact ConstructiveOrderedField.not_lt_of_le upper (Q.mul_pos hp hp)
theorem cusp_maximum : UnitLocalMax cusp mid := by
  refine ⟨1,by decide,fun x _ _ _ => ?_⟩
  simp only [cusp,Q.sub_self,mag_zero,Q.neg_zero]
  have h := mag_nonneg (x-mid)
  simpa only [Q.neg_zero] using (OrderedAdd.neg_le_iff.mpr h)
theorem cusp_no_derivative : ¬ ∃ v : Q, HasDerivAt cusp mid v := by
  rintro ⟨v,hv⟩
  have hz := interior_max_deriv_zero mid_interior.1 mid_interior.2 hv cusp_maximum
  subst v
  obtain ⟨d,hd,hh⟩ := hv 1 (by decide)
  let h := half d
  have hp : (0:Q) < h := half_pos hd
  have hb : mag h < d := by rw [mag_of_nonneg (Preorder.le_of_lt hp)]; exact half_lt hd
  have err := hh h (Preorder.ne_of_gt hp) hb
  have he : mid+h-mid=h := by rat_ring
  have hq : (-h)/h = (-1:Q) := by
    rw [Q.div_def,Q.neg_mul,Q.mul_inv_cancel h (Preorder.ne_of_gt hp)]
  simp only [cusp,he,Q.sub_self,mag_zero,Q.neg_zero,
    mag_of_nonneg (Preorder.le_of_lt hp),Q.sub_eq_add_neg,Q.neg_zero,Q.add_zero,hq,mag_neg,
    mag_of_nonneg (show (0:Q) ≤ 1 by decide)] at err
  exact Preorder.lt_irrefl _ err

#print axioms activation_derivative
#print axioms activation_interior_condition
#print axioms SourceAlgebra.activation_derivative_formula
#print axioms SourceAlgebra.activation_first_order_condition
#print axioms mid_interior
#print axioms peak_derivative
#print axioms peak_gap
#print axioms peak_maximum
#print axioms peak_stationary
#print axioms peak_balance
#print axioms boundary_control
#print axioms bowl_stationary
#print axioms bowl_not_maximum
#print axioms cusp_maximum
#print axioms cusp_no_derivative

end WitnessedDifference.ActivationScore
