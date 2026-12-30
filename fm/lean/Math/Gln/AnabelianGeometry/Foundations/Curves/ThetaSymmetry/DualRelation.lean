import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.CrossRelation

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {C : Cv K Ω}

theorem exists_Rr_dual (hC : C.IsCurveModelWithThetaCharacteristic) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (d : C.Dv → Ω)
    (hld : ∀ (V : C.CurvePlace₂) (t f f' : C.F) (m m' : ℤ), B.IsUnif V t →
      V.1.valuation f ≤ V.1.valuation t ^ (-m) → V.1.valuation f' ≤ V.1.valuation t ^ (-m') →
      C.cf V t (m + m') (f * f') = C.cf V t m f * C.cf V t m' f')
    (hR : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, IsLeadingCoeffRepresentative Φ d Z h)
    (hz : ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → (d D = 0 ↔ C.ℓ D ≠ 0))
    (u : C.CurvePlace₂ → Ωˣ) (hu : ∀ V V' : C.CurvePlace₂, V ≠ V' → ∀ f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt V'),
      (u V : Ω) * ResidueCoefficient Φ V f + (u V' : Ω) * ResidueCoefficient Φ V' f = 0)
    (Z : C.Dv) (hZ : Z.deg = (C.g : ℤ)) :
    ∃ h' : C.F, IsLeadingCoeffRepresentative Φ (fun D => d (2 • C.κ - D) *
      (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) D : Ω)) Z h' := by
  obtain ⟨h, hh, hhR⟩ := hR Z hZ
  have hdegV : ∀ V, (Z - C.pnt V).deg = (C.g : ℤ) - 1 := fun V => by
    rw [curveDivisor_deg_sub, pnt, divisor_deg_single_of_isFunField hC.1.1, hZ]
  have hzero : ∀ V, d (Z - C.pnt V) = 0 → d (2 • C.κ - (Z - C.pnt V)) *
      (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) (Z - C.pnt V) : Ω) = 0 := by
    intro V h0
    have h1 := (hz _ (hdegV V)).1 h0
    rw [← ell_two_smul_thetaCharacteristic_sub hC _ (hdegV V)] at h1
    have hdeg' : (2 • C.κ - (Z - C.pnt V)).deg = (C.g : ℤ) - 1 := by
      rw [curveDivisor_deg_sub, deg_two_smul_thetaCharacteristic hC, hdegV]; ring
    rw [(hz _ hdeg').2 h1, zero_mul]
  by_cases hex : ∃ V0, d (Z - C.pnt V0) ≠ 0
  · obtain ⟨V0, hV0⟩ := hex
    refine ⟨(d (2 • C.κ - (Z - C.pnt V0)) *
      (UnitPowerProduct (fun W => u W * CanonicalSignUnit Φ W) (Z - C.pnt V0) : Ω) / d (Z - C.pnt V0)) • h,
      Submodule.smul_mem _ _ hh, fun V => ?_⟩
    beta_reduce
    have hcf : ∀ c : Ω, C.cf V (Φ.t V) (Z V) (c • h) = c * C.cf V (Φ.t V) (Z V) h := by
      intro c
      have := (hc V (Φ.t V) (Φ.ht V)).2.1 (Z V) c h 0
      rwa [add_zero, laurentCoeff_zero hc (Φ.ht V), add_zero] at this
    rw [hcf, mul_left_comm, ← hhR V]
    by_cases hVV : V = V0
    · subst hVV
      exact (div_mul_cancel₀ _ hV0).symm
    · have rel := theta_cross_relation_canonical_dual hC hc Φ d hld hR u hu Z hZ (Ne.symm hVV)
      rw [div_mul_eq_mul_div, eq_div_iff hV0]
      linear_combination rel
  · simp only [not_exists, not_not] at hex
    refine ⟨0, Submodule.zero_mem _, fun V => ?_⟩
    beta_reduce
    rw [laurentCoeff_zero hc (Φ.ht V), mul_zero]
    exact hzero V (hex V)

end Cv

end PadicSections.G.ThetaVarieties
