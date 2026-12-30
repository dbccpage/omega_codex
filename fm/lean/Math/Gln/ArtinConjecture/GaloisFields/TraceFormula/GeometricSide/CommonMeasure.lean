import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.MeasureIdentity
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
  (G : GeometricSideData Tw n) (hEI : EIn T Tw n gc g S G)
  (hML : ∀ (i : ArtinGalois.PW.Fam Tw) {m : ℕ} (π : Fin m → Form k) (z : (Fin m → ℂ) × (Fin m → ℂ)),
    ∑ a, (base T).rank (π a) ≤ R → Reg (th R) 0 z → ∀ (Sf : Finset ((places k).P →₀ ℕ)) (cf : ((places k).P →₀ ℕ) → ℂ)
    (F : ((places k).P →₀ ℕ) → (W0 T Tw n gc).K → ℂ) (Lb : ℝ), 1 ≤ Lb → (∀ j ∈ Sf, F j ∈ (W0 T Tw n gc).LenK i Lb) →
    (W0 T Tw n gc).placewiseMean i (∑ j ∈ Sf, cf j • F j)
      (∑ j, sh ((W0 T Tw n gc).dat ((base T).star (π j))) (z.2 j) - ∑ a, sh ((W0 T Tw n gc).dat (π a)) (z.1 a)) =
    ∑ j ∈ Sf, cf j * (W0 T Tw n gc).placewiseMean i (F j)
      (∑ j, sh ((W0 T Tw n gc).dat ((base T).star (π j))) (z.2 j) - ∑ a, sh ((W0 T Tw n gc).dat (π a)) (z.1 a)))
  (η C O₄ : ℝ) (h4 : ∃ K₁ : ℝ, ∀ i, ∀ r ∈ Finset.Icc 1 R, ∀ Λ : ConfigurationMeasure k, IsLam g _ r (S.Φ i 0) M Λ →
    ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 ≤
      ENNReal.ofReal (K₁ * Tw.X i.1 ^ (O₄ - r * M) * Tw.T i.1 ^ (C * M)))
  (hN : Tw.N = 2 * n + 1)

include hM hRN hTF h6 hst hσ₁ h6H hRn hlam h7 hEI hML h4 hN in
theorem omega_of : ∃ Ω : ConfigurationMeasure k, ∀ r ∈ Finset.Icc 1 R, ∀ O ≥ O₄, EpsilonIntegralIdentity T gc G R r η C O M Ω := by
  by_cases hne : Nonempty (ArtinGalois.PW.Fam Tw)
  swap
  · exact ⟨zeroSpectralData, fun r hr O hO => ⟨fun i => absurd ⟨i⟩ hne, 0, fun i => absurd ⟨i⟩ hne⟩⟩
  obtain ⟨i0⟩ := hne
  have hϑ : 0 < th R := by unfold th; positivity
  obtain ⟨Ω, hΩint, hΩae⟩ : ∃ Ω : ConfigurationMeasure k, (∀ (m : ℕ) (π : Fin m → Form k) (G : (Fin m → ℝ) → ℂ),
      ∫ t, G t * Ω.d π t ∂Ω.ν π = ∫ t, G t * ((L0 T Tw n gc M g S hlam i0 (rkF T π)).d π t /
        E0f T Tw n gc R M i0 π t) ∂(L0 T Tw n gc M g S hlam i0 (rkF T π)).ν π) ∧
      ∀ (m : ℕ) (π : Fin m → Form k), ∀ᵐ t ∂Ω.ν π, ‖Ω.d π t‖ = 1 :=
    ⟨polarFormMeasure (L0 T Tw n gc M g S hlam i0) (rkF T) (E0f T Tw n gc R M i0)
        (measurable_baseMean T Tw n gc R M hM hRN hTF O₆ h6 hst i0) (exists_bound_inv_baseMean T Tw n gc R M hM hRN hTF σ₁ hσ₁ h6H i0)
        (fun m π e => total_rank_perm T π e) (baseMean_perm T Tw n gc R M hM hRN hTF O₆ h6 hst i0),
      fun m π G => integral_mul_mkOm_d _ _ _ _ _ _ _ π G, fun m π => ae_norm_mkOm_d_eq_one _ _ _ _ _ _ _ π⟩
  have K := keyK T Tw n gc R M hM hRN hTF O₆ h6 hst σ₁ hσ₁ h6H g S hRn hlam h7 i0 Ω hΩint
  refine ⟨Ω, fun r hr O hO => ⟨fun i l f hf => ⟨fun c => ?_, ?_⟩, ?_⟩⟩
  · have hπR : rkF T c.2.1 ≤ R := by rw [show rkF T c.2.1 = r from c.2.2]; exact (Finset.mem_Icc.1 hr).2
    obtain ⟨-, hc, B, hB⟩ := epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i f (max l 1) (le_max_right _ _)
      (lengthFiltration_mono T Tw n gc i (le_max_left _ _) hf) c.2.1 hπR
    haveI := (Ω.fin _ c.2.1).1
    exact (integrable_const B).mono' hc.aestronglyMeasurable (ae_of_all _ hB)
  · have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
    have hr1n : r ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hr).1, hrR.trans hRn⟩
    obtain ⟨a, haoff, hfa, hGE⟩ := hEI i r l f hf
    haveI : Nonempty (ConfigurationMeasure k) := ⟨zeroSpectralData⟩
    have hex : ∀ μ, ∃ Λ : ConfigurationMeasure k, μ ∈ a.support → IsLam g _ r (S.Φ i μ) M Λ ∧
        HasSum (fun c : Cf (base T) r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1)
          (GeometricRankTerm g _ r (S.Φ i μ)) := fun μ => by
      by_cases hμ : μ ∈ a.support
      · obtain ⟨Λ, h⟩ := hlam i μ (haoff μ hμ) r hr1n; exact ⟨Λ, fun _ => h⟩
      · exact ⟨zeroSpectralData, fun h => absurd h hμ⟩
    choose Λμ hΛμ using hex
    set Lb : ℝ := 1 + ∑ μ ∈ a.support, (len μ : ℝ) with hLb
    have hL1 : 1 ≤ Lb := by
      have := Finset.sum_nonneg (fun μ (_ : μ ∈ a.support) => (Nat.cast_nonneg (len μ) : (0 : ℝ) ≤ len μ)); linarith
    have hmemL : ∀ μ ∈ a.support, mon T Tw n gc i μ ∈ (W0 T Tw n gc).LenK i Lb := fun μ hμ =>
      lengthFiltration_mono T Tw n gc i (show (len μ : ℝ) ≤ Lb by
        have := Finset.single_le_sum (fun μ (_ : μ ∈ a.support) => (Nat.cast_nonneg (len μ) : (0 : ℝ) ≤ len μ)) hμ
        linarith) (mon_mem T Tw n gc i μ (haoff μ hμ))
    have hfs : f = ∑ μ ∈ a.support, a μ • mon T Tw n gc i μ := hfa
    have hterm : ∀ c : Cf (base T) r, ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, (∏ a, eps Tw i (c.2.1 a) (line M t a)) *
        ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (line M t) * Ω.d c.2.1 t ∂Ω.ν c.2.1 =
        ∑ μ ∈ a.support, a μ * (((c.1.val.factorial : ℂ))⁻¹ * ∫ t, (Λμ μ).d c.2.1 t ∂(Λμ μ).ν c.2.1) := by
      intro c
      have hπR : rkF T c.2.1 ≤ R := by rw [show rkF T c.2.1 = r from c.2.2]; exact hrR
      have hIM : ∀ μ ∈ a.support, ∃ G', IsMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1
          (fun a => (base T).star (c.2.1 a)) G' := fun μ hμ =>
        (epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i _ Lb hL1 (hmemL μ hμ) c.2.1 hπR).1
      choose! Gμ hGμ using hIM
      have hmc : ∀ t, ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (line M t) =
          ∑ μ ∈ a.support, a μ * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t) := fun t => by
        rw [hfs]
        exact continuedMean_sum _ hϑ a.support (fun μ => a μ) (fun μ => mon T Tw n gc i μ) Gμ hGμ
          (fun z hz => hML i c.2.1 z hπR hz a.support (fun μ => a μ) (fun μ => mon T Tw n gc i μ) Lb hL1 hmemL)
          (line_mem hϑ hM t)
      have hint : ∀ μ ∈ a.support, Integrable (fun t => EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t *
          Ω.d c.2.1 t) (Ω.ν c.2.1) := fun μ hμ => by
        obtain ⟨-, hc, B, hB⟩ := epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i _ Lb hL1 (hmemL μ hμ) c.2.1 hπR
        haveI := (Ω.fin _ c.2.1).1
        exact (integrable_const (B * 1)).mono' (hc.measurable.mul (Ω.fin _ c.2.1).2.1).aestronglyMeasurable
          (ae_of_all _ fun t => by
            rw [norm_mul]; exact mul_le_mul (hB t) ((Ω.fin _ c.2.1).2.2 t) (norm_nonneg _) ((norm_nonneg _).trans (hB t)))
      have e1 : (fun t => (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (line M t) *
          Ω.d c.2.1 t) = fun t => ∑ μ ∈ a.support, a μ * (EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i μ) c.2.1 t * Ω.d c.2.1 t) := by
        funext t; rw [hmc t, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        unfold EpsilonWeightedMean; ring
      rw [e1, integral_finset_sum _ fun μ hμ => (hint μ hμ).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [integral_const_mul]
      have := K r hr i μ (haoff μ hμ) (Λμ μ) (hΛμ μ hμ).1 c (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
      simp only [one_mul] at this
      rw [this]; ring
    have hsum := hasSum_sum (s := a.support) (f := fun μ (c : Cf (base T) r) =>
        a μ * (((c.1.val.factorial : ℂ))⁻¹ * ∫ t, (Λμ μ).d c.2.1 t ∂(Λμ μ).ν c.2.1))
      (fun μ hμ => ((hΛμ μ hμ).2).mul_left (a μ))
    rw [hGE]
    have hv : a.sum (fun μ c => c * GeometricRankTerm g _ r (S.Φ i μ)) = ∑ μ ∈ a.support, a μ * GeometricRankTerm g _ r (S.Φ i μ) := rfl
    rw [hv]
    convert hsum using 1
    funext c; exact hterm c
  · have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
    have hr1n : r ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hr).1, hrR.trans hRn⟩
    obtain ⟨K4, hK4⟩ := h4
    refine ⟨2 * |K4|, fun i => ?_⟩
    obtain ⟨Λi, hΛi, -⟩ := hlam i 0 (offS_zero₂ T Tw n gc) r hr1n
    have mem0 : mon T Tw n gc i 0 ∈ (W0 T Tw n gc).LenK i 1 := by
      simpa [len_zero] using mon_mem T Tw n gc i 0 (offS_zero₂ T Tw n gc)
    have hEP := fun {m : ℕ} (π : Fin m → Form k) (h : rkF T π ≤ R) =>
      epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i _ 1 le_rfl mem0 π h
    let E1 : ∀ {m : ℕ}, (Fin m → Form k) → (Fin m → ℝ) → ℂ := fun π t =>
      if rkF T π ≤ R then EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i 0) π t else 0
    let c1 : ∀ {m : ℕ}, (Fin m → Form k) → ℝ := fun π =>
      if h : rkF T π ≤ R then max 1 (Classical.choose (hEP π h).2.2) else 1
    have hE1m : ∀ m (π : Fin m → Form k), Measurable (E1 π) := fun m π => by
      by_cases h : rkF T π ≤ R
      · simp only [E1, h, if_true]; exact (hEP π h).2.1.measurable
      · simp only [E1, h, if_false]; exact measurable_const
    have hc1 : ∀ {m : ℕ} (π : Fin m → Form k), 0 < c1 π := fun π => by
      by_cases h : rkF T π ≤ R
      · simp only [c1, h, dif_pos]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
      · simp only [c1, h, dif_neg, not_false_eq_true]; exact one_pos
    have hB1 : ∀ m (π : Fin m → Form k) t, ‖E1 π t‖ ≤ c1 π := fun m π t => by
      by_cases h : rkF T π ≤ R
      · simp only [E1, c1, h, if_true, dif_pos]
        exact (Classical.choose_spec (hEP π h).2.2 t).trans (le_max_right _ _)
      · simp only [E1, c1, h, if_false, dif_neg, not_false_eq_true, norm_zero]; exact zero_le_one
    have hs1 : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) t, E1 (π ∘ e) (t ∘ e) = E1 π t := fun m π e t => by
      simp only [E1, total_rank_perm]
      by_cases h : rkF T π ≤ R
      · simp only [h, if_true]
        exact epsilonWeightedMean_perm T Tw n gc R M hM hRN hTF O₆ h6 hst i _ 1 le_rfl mem0 π h e t
      · simp only [h, if_false]
    let Λ' : ConfigurationMeasure k := patch (mkL Ω E1 c1 hE1m hc1 hB1 hs1) Λi (fun m => m ≤ r)
    have hΛ' : IsLam g _ r (S.Φ i 0) M Λ' := by
      have hΛi' := hΛi
      obtain ⟨Sg, νs, ds, h1, h2, h3⟩ := hΛi
      refine ⟨Sg, νs, ds, h1, h2, fun m π hπ F hFm hFb => ?_⟩
      have e : ∫ t, F t * Λ'.d π t ∂Λ'.ν π = ∫ t, F t * Λi.d π t ∂Λi.ν π := by
        by_cases hm : m ≤ r
        · show ∫ t, F t * (if m ≤ r then (mkL Ω E1 c1 hE1m hc1 hB1 hs1).d π t else Λi.d π t)
            ∂(if m ≤ r then (mkL Ω E1 c1 hE1m hc1 hB1 hs1).ν π else Λi.ν π) = _
          simp only [hm, if_true]
          rw [mkL_int]
          have hrk : rkF T π = r := hπ
          have hπR : rkF T π ≤ R := by rw [hrk]; exact hrR
          have hE1 : ∀ t, E1 π t = EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i 0) π t := fun t => if_pos hπR
          simp only [hE1]
          exact K r hr i 0 (offS_zero₂ T Tw n gc) Λi hΛi' ⟨⟨m, by omega⟩, π, hπ⟩ F hFm hFb
        · show ∫ t, F t * (if m ≤ r then (mkL Ω E1 c1 hE1m hc1 hB1 hs1).d π t else Λi.d π t)
            ∂(if m ≤ r then (mkL Ω E1 c1 hE1m hc1 hB1 hs1).ν π else Λi.ν π) = _
          simp only [hm, if_false]
      rw [e]; exact h3 m π hπ F hFm hFb
    have hb := hK4 i r hr Λ' hΛ'
    have hXe : Tw.X i.1 = (W0 T Tw n gc).X i := by
      show Tw.T i.1 ^ Tw.N = Tw.T i.1 ^ (2 * n + 1); rw [hN]
    have hX1 : 1 ≤ (W0 T Tw n gc).X i := one_le_pow₀ (T_one Tw i.1)
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    calc ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ∏ a, ‖eps Tw i (c.2.1 a) (line M t a)‖) ∂Ω.ν c.2.1
        ≤ ∑' c : Cf (base T) r, 2 * ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ‖Λ'.d c.2.1 t‖) ∂Λ'.ν c.2.1 := by
          refine ENNReal.tsum_le_tsum fun c => ?_
          have hm : (c.1 : ℕ) ≤ r := Nat.lt_succ_iff.1 c.1.isLt
          have hπR : rkF T c.2.1 ≤ R := by rw [show rkF T c.2.1 = r from c.2.2]; exact hrR
          obtain ⟨b, hb0, hbt⟩ := norm_epsilonWeightedMean_lower_bound T Tw n gc R M hM hRN hTF σ₁ hσ₁ h6H i c.2.1 hπR
          have eR : ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ‖Λ'.d c.2.1 t‖) ∂Λ'.ν c.2.1 =
              ∫⁻ t, ENNReal.ofReal (max (Cc c.2.1 t ^ (η * M)) 0 * (‖E1 c.2.1 t‖ * ‖Ω.d c.2.1 t‖)) ∂Ω.ν c.2.1 := by
            have ee : ∀ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ‖Λ'.d c.2.1 t‖) =
                ENNReal.ofReal (max (Cc c.2.1 t ^ (η * M)) 0 * ‖Λ'.d c.2.1 t‖) := fun t => ofReal_pos _ _ (norm_nonneg _)
            simp only [ee]
            show ∫⁻ t, ENNReal.ofReal (max (Cc c.2.1 t ^ (η * M)) 0 *
                ‖(if (c.1 : ℕ) ≤ r then (mkL Ω E1 c1 hE1m hc1 hB1 hs1).d c.2.1 t else Λi.d c.2.1 t)‖)
              ∂(if (c.1 : ℕ) ≤ r then (mkL Ω E1 c1 hE1m hc1 hB1 hs1).ν c.2.1 else Λi.ν c.2.1) = _
            simp only [hm, if_true]
            exact mkL_lint Ω E1 c1 hE1m hc1 hB1 hs1 c.2.1 _ fun t => le_max_right _ _
          rw [eR, ← lintegral_const_mul' 2 _ (by simp)]
          refine lintegral_mono_ae ?_
          filter_upwards [hΩae _ c.2.1] with t ht
          have hE1 : E1 c.2.1 t = EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i 0) c.2.1 t := if_pos hπR
          rw [ofReal_pos _ _ (Finset.prod_nonneg fun a _ => norm_nonneg _), ht, mul_one, hE1, h2,
            ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          have h3 := (hbt t).2
          rw [norm_prod] at h3
          have hp : 0 ≤ max (Cc c.2.1 t ^ (η * M)) 0 := le_max_right _ _
          nlinarith [mul_le_mul_of_nonneg_left h3 hp]
      _ = 2 * ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ‖Λ'.d c.2.1 t‖) ∂Λ'.ν c.2.1 :=
          ENNReal.tsum_mul_left
      _ ≤ 2 * ENNReal.ofReal (K4 * Tw.X i.1 ^ (O₄ - r * M) * Tw.T i.1 ^ (C * M)) := by gcongr
      _ ≤ ENNReal.ofReal (2 * |K4| * (W0 T Tw n gc).X i ^ (O - r * M) * (W0 T Tw n gc).T i ^ (C * M)) := by
          rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          rw [hXe]
          have hT0 : 0 ≤ Tw.T i.1 ^ (C * M) := Real.rpow_nonneg (le_trans zero_le_one (T_one Tw i.1)) _
          have hXa : (W0 T Tw n gc).X i ^ (O₄ - r * M) ≤ (W0 T Tw n gc).X i ^ (O - r * M) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          have hX0 : 0 ≤ (W0 T Tw n gc).X i ^ (O₄ - r * M) := Real.rpow_nonneg (by linarith) _
          have : K4 * (W0 T Tw n gc).X i ^ (O₄ - r * M) ≤ |K4| * (W0 T Tw n gc).X i ^ (O - r * M) :=
            (mul_le_mul_of_nonneg_right (le_abs_self K4) hX0).trans (mul_le_mul_of_nonneg_left hXa (abs_nonneg _))
          have h' := mul_le_mul_of_nonneg_right this hT0
          show 2 * (K4 * (W0 T Tw n gc).X i ^ (O₄ - r * M) * Tw.T i.1 ^ (C * M)) ≤
            2 * |K4| * (W0 T Tw n gc).X i ^ (O - r * M) * Tw.T i.1 ^ (C * M)
          calc 2 * (K4 * (W0 T Tw n gc).X i ^ (O₄ - r * M) * Tw.T i.1 ^ (C * M))
              ≤ 2 * (|K4| * (W0 T Tw n gc).X i ^ (O - r * M) * Tw.T i.1 ^ (C * M)) := by linarith
            _ = _ := by ring
end

end ArtinGaloisProofs.GeometricSideMeanSymmetry
