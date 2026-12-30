import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.ValuationCongruences
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.Charts
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.Statement

noncomputable section

open Polynomial

namespace PadicSections
namespace H

universe u

open PadicSections.K

theorem GExBAt_holds : PadicSections.J.S1ExistSAt.{u} := by
  intro Om _ O fO g F Fb _ _ _ _ C Cb V W a b hV hK
  rcases hK with ⟨a', b', hV', hW⟩ | ⟨u, w, hV2, hW2⟩
  · have ea : a = a' := Subtype.ext (PadicSections.J.const_eq_of_valuation_sub_lt_one₂ V hV.1 hV'.1)
    have eb : b = b' := Subtype.ext (PadicSections.J.const_eq_of_valuation_sub_lt_one₂ V hV.2 hV'.2)
    subst ea; subst eb; exact hW
  · have ha : (a : Om) ≠ 0 := by
      intro h0
      have hx : V.1.valuation C.x < 1 := by
        have := hV.1; rw [h0, map_zero, sub_zero] at this; exact this
      have h1 := PadicSections.K.PlaceChartPoint.mul_lt V hx (PadicSections.K.PlaceChartPoint.le_of_lt_sub V hV2.1)
      rw [mul_inv_cancel₀ (PadicSections.J.curve_x_ne_zero C), map_one] at h1
      exact lt_irrefl _ h1
    have hV2' := PadicSections.J.secondChart_of_affineChart C g V ha hV
    have eu : (u : Om) = (a : Om)⁻¹ := PadicSections.J.const_eq_of_valuation_sub_lt_one₂ V hV2.1 hV2'.1
    have ew : (w : Om) = (b : Om) * (a : Om)⁻¹ ^ (g + 1) := PadicSections.J.const_eq_of_valuation_sub_lt_one₂ V hV2.2 hV2'.2
    have e1 : u * a = 1 := by
      apply Subtype.ext; push_cast; rw [eu]; exact inv_mul_cancel₀ ha
    have e2 : w * a ^ (g + 1) = b := by
      apply Subtype.ext; push_cast; rw [ew, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    have r1 : IsLocalRing.residue O u * IsLocalRing.residue O a = 1 := by
      rw [← map_mul, e1, map_one]
    have r2 : IsLocalRing.residue O w * IsLocalRing.residue O a ^ (g + 1) = IsLocalRing.residue O b := by
      rw [← map_pow, ← map_mul, e2]
    have hu0 : IsLocalRing.residue O u ≠ 0 := left_ne_zero_of_mul_eq_one r1
    have hinv : (IsLocalRing.residue O u)⁻¹ = IsLocalRing.residue O a := by
      exact inv_eq_of_mul_eq_one_right r1
    have hf := PadicSections.J.affineChart_of_secondChart Cb g W hu0 hW2
    rw [hinv, r2] at hf
    exact hf

end H
end PadicSections

end
