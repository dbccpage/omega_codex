import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.DualRelation
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Main
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem thetaSymmetry_of (hUq : PlaceDivisorEighthStatement) : J3c := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d hd
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC.1
  obtain ⟨hd1, hz, hR⟩ := placeDivisorSeventhStatement_holds p K k Ω hp hU C hC.1 Φ d hd
  have hld : ∀ (V : C.CurvePlace₂) (t f f' : C.F) (m m' : ℤ), B.IsUnif V t →
      V.1.valuation f ≤ V.1.valuation t ^ (-m) → V.1.valuation f' ≤ V.1.valuation t ^ (-m') →
      C.cf V t (m + m') (f * f') = C.cf V t m f * C.cf V t m' f' :=
    fun V t f f' m m' ht hf hf' => (placeDivisorFourthStatement_holds p K k Ω hp hU C hC.1 V t f f' m m' ht hf hf').1
  obtain ⟨u, hu⟩ := Cv.exists_units_residue_sum_eq_zero hC hc Φ
  have hE := hUq p K k Ω hp hU C hC.1 Φ d hd _
    (fun Z hZ => Cv.exists_Rr_dual hC hc Φ d hld hR hz u hu Z hZ)
  have he0 : d (2 • C.κ - Φ.D₀) *
      (Cv.UnitPowerProduct (fun W => u W * Cv.CanonicalSignUnit Φ W) Φ.D₀ : Ω) ≠ 0 := by
    intro h0
    have hdeg : (2 • C.κ - Φ.D₀).deg = (C.g : ℤ) - 1 := by
      rw [Cv.curveDivisor_deg_sub, Cv.deg_two_smul_thetaCharacteristic hC, Φ.hdeg]; ring
    have h1 := hE _ hdeg
    beta_reduce at h1
    rw [h0, zero_mul, sub_sub_cancel, hd1, one_mul] at h1
    exact Units.ne_zero _ h1
  refine ⟨fun W => u W * Cv.CanonicalSignUnit Φ W, Units.mk0 _ he0, fun D hD => ?_⟩
  rw [Units.val_mk0]
  exact hE D hD

end PadicSections.G.ThetaVarieties
