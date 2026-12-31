import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Frames.UnitCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.RiemannRochShift
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace LeadingCoefficientPrincipal

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem ell_sub {f : C.F} (hf : f ≠ 0) {Df : C.Dv} (hD : B.IsDivOf Ω C.F f Df) (D : C.Dv) :
    C.ℓ (D - Df) = C.ℓ D := by
  have e := RiemannRochSpaceTranslate.riemannRochSpace_add_principal (D := D - Df) hf hD
  rw [sub_add_cancel] at e
  unfold Cv.ℓ
  rw [e, RiemannRochSpaceTranslate.finrank_map (inv_ne_zero hf)]

theorem lead_ne (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (V : C.CurvePlace₂) {f : C.F} (hf : f ≠ 0) {Df : C.Dv}
    (hD : B.IsDivOf Ω C.F f Df) : C.lead Φ V Df f ≠ 0 := by
  intro h0
  have ht := Φ.ht V
  have hv := hD V (Φ.t V) ht
  have hv0 : V.1.valuation (Φ.t V) ≠ 0 := Voc_unif_ne_zero V ht
  have hpos : 0 < V.1.valuation (Φ.t V) := zero_lt_iff.2 hv0
  have hN := (hc V (Φ.t V) ht).2.2.1 f
  have h1 : ∀ j, -(Df V) < j → C.cf V (Φ.t V) j f = 0 :=
    (hN (-(Df V))).1 (by rw [neg_neg, hv])
  have h2 : ∀ j, -(Df V) - 1 < j → C.cf V (Φ.t V) j f = 0 := by
    intro j hj
    rcases lt_or_eq_of_le (show -(Df V) ≤ j by omega) with h | h
    · exact h1 j h
    · rw [← h]; exact h0
  have h3 := (hN (-(Df V) - 1)).2 h2
  rw [hv, show -(-(Df V) - 1) = Df V + 1 by ring, zpow_add₀ hv0, zpow_one] at h3
  have h4 : V.1.valuation (Φ.t V) ^ Df V * V.1.valuation (Φ.t V) < V.1.valuation (Φ.t V) ^ Df V :=
    mul_lt_of_lt_one_right (zpow_pos hpos _) ht.1
  exact absurd h3 (not_le.2 h4)

theorem lead_mul (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (V : C.CurvePlace₂) {f h : C.F} {Df Z : C.Dv}
    (hD : B.IsDivOf Ω C.F f Df) (hh : V.1.valuation h ≤ V.1.valuation (Φ.t V) ^ (-(Z V))) :
    C.cf V (Φ.t V) ((Z - Df) V) (f * h) = C.lead Φ V Df f * C.cf V (Φ.t V) (Z V) h := by
  have ht := Φ.ht V
  have hf : V.1.valuation f ≤ V.1.valuation (Φ.t V) ^ (-(-(Df V))) := by
    rw [neg_neg, hD V (Φ.t V) ht]
  have := LeadingCoefficientMul₂.mul_lead C ht (hc V _ ht).1 (hc V _ ht).2.1 (hc V _ ht).2.2.1 hf hh
  rw [show -(Df V) + Z V = (Z - Df) V by simp [Finsupp.sub_apply]; ring] at this
  exact this

theorem deg_eq_zero_of_isDivOf₇ (hΩ : IsAlgClosed Ω) (hC : C.IsCurveModel) {f : C.F} (hf : f ≠ 0) {Df : C.Dv}
    (hD : B.IsDivOf Ω C.F f Df) : Df.deg = 0 :=
  deg_principal_divisor_eq_zero hC.1 hf hD

end LeadingCoefficientPrincipal
end PadicSections.G.ThetaVarieties
