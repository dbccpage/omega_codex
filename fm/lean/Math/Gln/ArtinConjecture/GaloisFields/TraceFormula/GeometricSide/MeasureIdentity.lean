import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.BaseMean
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

lemma lengthFiltration_mono (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw) {l l' : ℝ}
    (h : l ≤ l') : (W0 T Tw n gc).LenK i l ≤ (W0 T Tw n gc).LenK i l' :=
  Submodule.span_mono fun f ⟨μ, h1, h2, h3⟩ => ⟨μ, h1, h2.trans h, h3⟩

section
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (hM : 0 ≤ M)
  (hRN : R < Tw.N)
  (hTF : ∀ π : Form k, (base T).rank π < Tw.N → ∀ x₀ : ℝ, ∃ K₁ > (0 : ℝ), ∀ i, Differentiable ℂ (eps Tw i π) ∧
    ∀ u : ℂ, |u.re| ≤ x₀ → K₁⁻¹ * Tw.X i.1 ^ (-((base T).rank π * u.re)) ≤ ‖eps Tw i π u‖ ∧
      ‖eps Tw i π u‖ ≤ K₁ * Tw.X i.1 ^ (-((base T).rank π * u.re)))
  (O₆ : ℝ) (h6 : ∀ σ₀ : ℝ, ∃ K₁ : ℝ, ∀ i l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l, ∀ (m m' : ℕ) (π : Fin m → Form k)
    (ρ : Fin m' → Form k), ∑ a, (base T).rank (π a) ≤ R → ∑ a, (base T).rank (ρ a) ≤ 2 * R →
    ∃ G, IsMean (W0 T Tw n gc) (th R) i f π ρ G ∧ ∀ σ z, 0 ≤ σ → σ ≤ σ₀ → Reg (th R) σ z →
      ‖G z‖ ≤ K₁ * l ^ (σ + O₆) * (W0 T Tw n gc).integralLpNorm 2 f)
  (hst : ∀ π : Form k, (base T).rank ((base T).star π) = (base T).rank π)
  (σ₁ : ℝ) (hσ₁ : σ₁ ≤ M)
  (h6H : ∀ i (m : ℕ) (π : Fin m → Form k) σ t, ∑ a, (base T).rank (π a) ≤ R → σ₁ ≤ σ →
    ‖ContinuedMean (W0 T Tw n gc) (th R) i 1 π (line σ t) - 1‖ ≤ 1 / 2)
  (g : GlobalChoices k) {κ : ℕ} {Os : ℝ} (S : Sys T Tw n gc g κ Os) (hRn : R ≤ n)
  (hlam : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ r ∈ Finset.Icc 1 n, ∃ Λ : ConfigurationMeasure k, IsLam g _ r (S.Φ i μ) M Λ ∧
      HasSum (fun c : Cf (base T) r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1) (GeometricRankTerm g _ r (S.Φ i μ)))
  (h7 : ∀ r ∈ Finset.Icc 1 R, ∀ i i' μ μ' (Λ Λ' : ConfigurationMeasure k), IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' →
      IsLam g _ r (S.Φ i μ) M Λ → IsLam g _ r (S.Φ i' μ') M Λ' → ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ),
      Continuous F → HasCompactSupport F →
      ∫ t, F t * ((∏ a, eps Tw i' (c.2.1 a) (line M t a)) *
        ContinuedMean (W0 T Tw n gc) (th R) i' (mon T Tw n gc i' μ') c.2.1 (line M t)) * Λ.d c.2.1 t ∂Λ.ν c.2.1 =
      ∫ t, F t * ((∏ a, eps Tw i (c.2.1 a) (line M t a)) *
        ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)) * Λ'.d c.2.1 t ∂Λ'.ν c.2.1)

def L0 (i0 : ArtinGalois.PW.Fam Tw) (r : ℕ) : ConfigurationMeasure k :=
  if h : r ∈ Finset.Icc 1 n then Classical.choose (hlam i0 0 (offS_zero₂ T Tw n gc) r h) else zeroSpectralData

include hlam in
lemma L0_spec (i0 : ArtinGalois.PW.Fam Tw) (r : ℕ) (h : r ∈ Finset.Icc 1 n) :
    IsLam g _ r (S.Φ i0 0) M (L0 T Tw n gc M g S hlam i0 r) := by
  unfold L0; rw [dif_pos h]; exact (Classical.choose_spec (hlam i0 0 (offS_zero₂ T Tw n gc) r h)).1

include hM hRN hTF h6 hst hσ₁ h6H hRn h7 in
theorem keyK (i0 : ArtinGalois.PW.Fam Tw) (Ω : ConfigurationMeasure k)
    (hΩ : ∀ (m : ℕ) (π : Fin m → Form k) (G : (Fin m → ℝ) → ℂ), ∫ t, G t * Ω.d π t ∂Ω.ν π =
      ∫ t, G t * ((L0 T Tw n gc M g S hlam i0 (rkF T π)).d π t / E0f T Tw n gc R M i0 π t)
        ∂(L0 T Tw n gc M g S hlam i0 (rkF T π)).ν π)
    (r : ℕ) (hr : r ∈ Finset.Icc 1 R) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (hμ : IsSupportedOffS T Tw n gc μ) (Λ : ConfigurationMeasure k)
    (hΛ : IsLam g _ r (S.Φ i μ) M Λ) (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ) (hFm : Measurable F)
    (hFb : ∃ B, ∀ t, ‖F t‖ ≤ B) :
    ∫ t, F t * (EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t * Ω.d c.2.1 t) ∂Ω.ν c.2.1 =
      ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 := by
  have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
  have hr1n : r ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hr).1, hrR.trans hRn⟩
  have hrk : rkF T c.2.1 = r := c.2.2
  have hπR : rkF T c.2.1 ≤ R := by rw [hrk]; exact hrR
  have e1 : ∫ t, F t * (EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t * Ω.d c.2.1 t) ∂Ω.ν c.2.1 =
      ∫ t, (F t * EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t) * Ω.d c.2.1 t ∂Ω.ν c.2.1 := by
    congr 1; funext t; ring
  rw [e1, hΩ (c.1 : ℕ) c.2.1 (fun t => F t * EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t), hrk]
  have hE0 : ∀ t, E0f T Tw n gc R M i0 c.2.1 t = EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t :=
    fun t => if_pos hπR
  simp only [hE0]
  have hΛ0 := L0_spec T Tw n gc M g S hlam i0 r hr1n
  set Λ0 := L0 T Tw n gc M g S hlam i0 r with hΛ0def
  have mem0 : mon T Tw n gc i0 0 ∈ (W0 T Tw n gc).LenK i0 1 := by
    simpa [len_zero] using mon_mem T Tw n gc i0 0 (offS_zero₂ T Tw n gc)
  obtain ⟨-, hc0, B0, hB0⟩ := epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i0 _ 1 le_rfl mem0 c.2.1 hπR
  obtain ⟨-, hci, Bi, hBi⟩ := epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i _ (max 1 (len μ)) (le_max_left _ _)
    (lengthFiltration_mono T Tw n gc i (le_max_right _ _) (mon_mem T Tw n gc i μ hμ)) c.2.1 hπR
  obtain ⟨b, hb, hbt⟩ := norm_epsilonWeightedMean_lower_bound T Tw n gc R M hM hRN hTF σ₁ hσ₁ h6H i0 c.2.1 hπR
  obtain ⟨BF, hBF⟩ := hFb
  haveI := (Λ.fin _ c.2.1).1
  haveI := (Λ0.fin _ c.2.1).1
  have hne : ∀ t, EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t ≠ 0 := fun t h0 => by
    have := (hbt t).1; rw [h0, norm_zero] at this; linarith
  have hφm : Measurable fun t => EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t * Λ.d c.2.1 t :=
    hc0.measurable.mul (Λ.fin _ c.2.1).2.1
  have hψm : Measurable fun t => EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t * Λ0.d c.2.1 t :=
    hci.measurable.mul (Λ0.fin _ c.2.1).2.1
  have hφi : Integrable (fun t => EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t * Λ.d c.2.1 t) (Λ.ν c.2.1) :=
    (integrable_const (B0 * 1)).mono' hφm.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [norm_mul]; exact mul_le_mul (hB0 t) ((Λ.fin _ c.2.1).2.2 t) (norm_nonneg _) ((norm_nonneg _).trans (hB0 t)))
  have hψi : Integrable (fun t => EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t * Λ0.d c.2.1 t) (Λ0.ν c.2.1) :=
    (integrable_const (Bi * 1)).mono' hψm.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [norm_mul]; exact mul_le_mul (hBi t) ((Λ0.fin _ c.2.1).2.2 t) (norm_nonneg _) ((norm_nonneg _).trans (hBi t)))
  have hG : Measurable fun t => F t * (EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t)⁻¹ :=
    hFm.mul hc0.measurable.inv
  have hGb : ∃ B, ∀ t, ‖F t * (EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t)⁻¹‖ ≤ B :=
    ⟨BF * b⁻¹, fun t => by
      rw [norm_mul, norm_inv]
      exact mul_le_mul (hBF t) (inv_anti₀ hb (hbt t).1) (inv_nonneg.2 (norm_nonneg _)) ((norm_nonneg _).trans (hBF t))⟩
  have hext := cplx_ext hφm hψm hφi hψi (fun F' hF' hF'c => by
    have := h7 r hr i i0 μ 0 Λ Λ0 hμ (offS_zero₂ T Tw n gc) hΛ hΛ0 c F' hF' hF'c
    simpa only [EpsilonWeightedMean, mul_assoc] using this) _ hG hGb
  have l1 : ∫ t, F t * (EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t)⁻¹ *
      (EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t * Λ.d c.2.1 t) ∂Λ.ν c.2.1 = ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 := by
    congr 1; funext t; field_simp [hne t]
  have r1 : ∫ t, F t * (EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t)⁻¹ *
      (EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t * Λ0.d c.2.1 t) ∂Λ0.ν c.2.1 =
      ∫ t, F t * EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t *
        (Λ0.d c.2.1 t / EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) c.2.1 t) ∂Λ0.ν c.2.1 := by
    congr 1; funext t; ring
  rw [← r1, ← hext, l1]
end

end ArtinGaloisProofs.GeometricSideMeanSymmetry
