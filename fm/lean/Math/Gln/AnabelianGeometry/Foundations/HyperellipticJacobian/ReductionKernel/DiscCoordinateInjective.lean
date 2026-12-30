import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.SmoothnessStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.SecondChart
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.IntegralCoordinates

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

def S1DelZ : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F]
  (C : PadicSections.K.KCurve Om F (fO.map (algebraMap O Om))), PadicSections.K.HasHyperellipticGoodReduction O fO g →
  ∀ P R : PadicSections.B.HPlace Om F, PadicSections.K.IsCoordinateDifference O C g P R 0 → P = R

theorem derivative_eval_ne_zero_of_squarefree {k : Type u} [Field k] [IsAlgClosed k] {p : k[X]} (hp : Squarefree p) {x : k}
    (hx : p.eval x = 0) : p.derivative.eval x ≠ 0 := by
  have sep : p.Separable := PerfectField.separable_iff_squarefree.2 hp
  have := sep.aeval_derivative_ne_zero (x := x) (by rwa [coe_aeval_eq_eval])
  rwa [coe_aeval_eq_eval] at this

theorem S1DelZ_of (hU : PadicSections.K.CurvePointPlaceUnique.{u}) (hS : PadicSections.K.GoodReductionSmooth.{u}) : S1DelZ.{u} := by
  intro Om _ _ O fO g F _ _ C hG P R hD
  obtain ⟨hs, _⟩ := hS Om O fO g hG
  have hU' := hU Om F _ g C hs P R
  have := PadicSections.K.residueFieldIsAlgClosed_holds₂ Om O
  have h2 : IsUnit (2 : O) := hG.2.1
  have hf : fO.natDegree ≤ 2 * g + 2 := hG.2.2.1
  rcases hD with ⟨a, b, a', b', hP, hR, ha, hb, hcase⟩ | ⟨u, w, u', w', hP, hR, hu, hu', hw, hcase⟩
  · have e1 := integral_sq_eq_eval_of_at C P hP
    have e2 := integral_sq_eq_eval_of_at C R hR
    rcases hcase with ⟨hb0, hd⟩ | ⟨hb0, hd⟩
    · have haa : a = a' := Subtype.ext (sub_eq_zero.1 hd.symm)
      subst haa
      have hbb : b = b' := eq_of_sq_eq_of_residue_eq (e1.trans e2.symm) hb hb0 h2
      subst hbb
      exact hU'.1 _ _ hP hR
    · have hbb : b = b' := Subtype.ext (sub_eq_zero.1 hd.symm)
      subst hbb
      have hroot : (fO.map (IsLocalRing.residue O)).eval (IsLocalRing.residue O a) = 0 := by
        rw [eval_map_residue_eq_residue_eval, ← e1, map_pow, hb0, zero_pow two_ne_zero]
      have haa : a = a' := root_eq_of_residue_eq_of_simple fO (e1.symm.trans e2) ha
        (derivative_eval_ne_zero_of_squarefree hG.2.2.2.1 hroot)
      subst haa
      exact hU'.1 _ _ hP hR
  · have e1 := integral_sq_eq_eval_reflect_of_secondChart C g hf P hP
    have e2 := integral_sq_eq_eval_reflect_of_secondChart C g hf R hR
    have fin : ∀ u w : O, C.IsSecondChartPoint g P u w → C.IsSecondChartPoint g R u w → P = R := by
      intro u w hP hR
      by_cases hu0 : (u : Om) = 0
      · rw [hu0] at hP hR
        exact hU'.2 _ hP hR
      · exact hU'.1 _ _ (at_of_secondChart_of_ne_zero C g P hP hu0) (at_of_secondChart_of_ne_zero C g R hR hu0)
    rcases hcase with ⟨hw0, hd⟩ | ⟨hw0, hd⟩
    · have huu : u = u' := Subtype.ext (sub_eq_zero.1 hd.symm)
      subst huu
      have hww : w = w' := eq_of_sq_eq_of_residue_eq (e1.trans e2.symm) hw hw0 h2
      subst hww
      exact fin _ _ hP hR
    · have hww : w = w' := Subtype.ext (sub_eq_zero.1 hd.symm)
      subst hww
      have hdeg : 2 * g + 1 ≤ (fO.map (IsLocalRing.residue O)).natDegree := hG.2.2.2.2
      have hfb : (fO.map (IsLocalRing.residue O)).natDegree ≤ 2 * g + 2 := natDegree_map_le.trans hf
      have hc0 : (fO.map (IsLocalRing.residue O)).coeff (2 * g + 2) = 0 := by
        have h3 := congrArg (IsLocalRing.residue O) e1
        rw [map_pow, hw0, zero_pow two_ne_zero, ← eval_map_residue_eq_residue_eval, hu, ← coeff_zero_eq_eval_zero,
          ← reflect_map, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at h3
        exact h3.symm
      have hne : fO.map (IsLocalRing.residue O) ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hdeg; omega
      have hnd : (fO.map (IsLocalRing.residue O)).natDegree = 2 * g + 1 := by
        rcases (show (fO.map (IsLocalRing.residue O)).natDegree = 2 * g + 1 ∨
            (fO.map (IsLocalRing.residue O)).natDegree = 2 * g + 2 by omega) with h | h
        · exact h
        · exfalso
          have h4 := leadingCoeff_ne_zero.2 hne
          rw [leadingCoeff, h, hc0] at h4
          exact h4 rfl
      have hc1 : (fO.map (IsLocalRing.residue O)).coeff (2 * g + 1) ≠ 0 := by
        have h4 := leadingCoeff_ne_zero.2 hne
        rwa [leadingCoeff, hnd] at h4
      have hder : ((reflect (2 * g + 2) fO).map (IsLocalRing.residue O)).derivative.eval
          (IsLocalRing.residue O u) ≠ 0 := by
        rw [hu, ← coeff_zero_eq_eval_zero, coeff_derivative]
        simp only [zero_add, Nat.cast_zero, mul_one]
        rw [← reflect_map, coeff_reflect, revAt_le (by omega : 1 ≤ 2 * g + 2),
          show 2 * g + 2 - 1 = 2 * g + 1 by omega]
        exact hc1
      have huu : u = u' := root_eq_of_residue_eq_of_simple (reflect (2 * g + 2) fO) (e1.symm.trans e2)
        (hu.trans hu'.symm) hder
      subst huu
      exact fin _ _ hP hR

end J
end PadicSections

end
