import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.PlaceCoordinates
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.SecondChart

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

variable {Om : Type u} [Field Om] {O : ValuationSubring Om}

theorem eval_map_coe_valuationSubring (G : O[X]) (a : O) :
    (G.map (algebraMap O Om)).eval (a : Om) = ((G.eval a : O) : Om) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap O Om) a

theorem eval_map_residue_eq_residue_eval (G : O[X]) (a : O) :
    (G.map (IsLocalRing.residue O)).eval (IsLocalRing.residue O a) =
      IsLocalRing.residue O (G.eval a) := by
  rw [eval_map]
  exact eval₂_at_apply _ a

theorem root_eq_of_residue_eq_of_simple (G : O[X]) {a a' : O} (h : G.eval a = G.eval a')
    (hr : IsLocalRing.residue O a = IsLocalRing.residue O a')
    (hd : (G.map (IsLocalRing.residue O)).derivative.eval (IsLocalRing.residue O a) ≠ 0) :
    a = a' := by
  obtain ⟨k, hk⟩ := binomExpansion G a (a' - a)
  rw [add_sub_cancel, ← h] at hk
  have h0 : (a' - a) * (G.derivative.eval a + k * (a' - a)) = 0 := by linear_combination -hk
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact (sub_eq_zero.1 h1).symm
  · exfalso
    apply hd
    rw [derivative_map, eval_map_residue_eq_residue_eval]
    have h2 := congrArg (IsLocalRing.residue O) h1
    rw [map_add, map_mul, map_sub, hr, sub_self, mul_zero, add_zero, map_zero] at h2
    exact h2

theorem eq_of_sq_eq_of_residue_eq {b b' : O} (h : b ^ 2 = b' ^ 2)
    (hr : IsLocalRing.residue O b = IsLocalRing.residue O b') (hb : IsLocalRing.residue O b ≠ 0)
    (h2 : IsUnit (2 : O)) : b = b' := by
  have h0 : (b - b') * (b + b') = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exfalso
    have h3 := congrArg (IsLocalRing.residue O) h1
    rw [map_add, ← hr, ← two_mul, map_zero] at h3
    have h4 : IsLocalRing.residue O 2 ≠ 0 := (h2.map (IsLocalRing.residue O)).ne_zero
    rw [map_ofNat] at h4
    exact mul_ne_zero h4 hb h3

variable {F : Type u} [Field F] [Algebra Om F] {fO : O[X]}

theorem integral_sq_eq_eval_of_at (C : PadicSections.K.KCurve Om F (fO.map (algebraMap O Om))) (V : PadicSections.B.HPlace Om F)
    {a b : O} (h : C.IsFirstChartPoint V a b) : b ^ 2 = fO.eval a := by
  have h1 := sq_eq_eval_of_valuation_sub_lt_one V C.eq h.1 h.2
  rw [eval_map_coe_valuationSubring] at h1
  exact Subtype.ext (by simpa using h1)

theorem integral_sq_eq_eval_reflect_of_secondChart (C : PadicSections.K.KCurve Om F (fO.map (algebraMap O Om))) (g : ℕ)
    (hf : fO.natDegree ≤ 2 * g + 2) (V : PadicSections.B.HPlace Om F) {u w : O} (h : C.IsSecondChartPoint g V u w) :
    w ^ 2 = (reflect (2 * g + 2) fO).eval u := by
  have he := secondChart_equation C g ((natDegree_map_le).trans hf)
  have h1 := sq_eq_eval_of_valuation_sub_lt_one V he h.1 h.2
  rw [reflect_map, eval_map_coe_valuationSubring] at h1
  exact Subtype.ext (by simpa using h1)

end J
end PadicSections

end
