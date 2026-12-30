import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.TruncatedIdentity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

lemma ident {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (hr : 0 < r)
    (hKey : Key) (hAF3 : EigenfunctionInfiniteCenterAlt) (hComp : Comp) (hSp2 : BilinearSpectralMeasure) (hXM : IsobaricDataBorel) (j₃ : ℕ)
    (hj₃ : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (p : InfinitePlace k) (cj : Bool) (u : ℂ) (α : RamanujanSelberg.G k r → ℂ), IsAdelicTestFunction₂ Sg α →
      ∃ β, IsAdelicTestFunction₂ Sg β ∧ ∀ f, HasContinuousRightDerivatives j₃ f → Continuous (cap p cj u f) ∧ Z.R β f = Z.R α (cap p cj u f))
    (Sg : Finset (RamanujanSelberg.Pl k)) (L J₀ : ℕ) (α κ : ℕ → RamanujanSelberg.G k r → ℂ) (hακ : ∀ i, IsAdelicTestFunction₂ Sg (α i) ∧ Z.L2 Sg (κ i))
    (hG : ∀ (v : RamanujanSelberg.G k r → ℂ) (B : ℝ), Good Z Sg J₀ L B v →
      (∃ B' : ℝ, ∀ᶠ i in atTop, Good Z Sg J₀ L B' (Z.R (α i) v)) ∧
      (∀ᶠ i in atTop, ∀ ν d ν' d', Z.IsMixedSpectralMeasure Sg v (κ i) ν d → Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G →
        ∫ x, G x * d' x ∂ν' = ∫ x, G x * d x ∂ν) ∧
      ∀ ν d, Z.IsWhittakerSpectralMeasure Sg v ν d → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ ν' d',
        Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ‖∫ x, G x * d' x ∂ν' - ∫ x, G x * d x ∂ν‖ ≤ ε)
    (hex : ∀ (v : RamanujanSelberg.G k r → ℂ) (B : ℝ), Good Z Sg J₀ L B v → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg v ν d)
    (p : InfinitePlace k) (cj : Bool) (u : ℂ) (w : RamanujanSelberg.G k r → ℂ) (B₀ B₁ : ℝ)
    (hgΩ : Good Z Sg J₀ L B₀ (cap p cj u w)) (hgw : Good Z Sg J₀ L B₁ w) (hcw : HasContinuousRightDerivatives j₃ w)
    (e : Dat k → ℂ) (he : Measurable e)
    (hprod : ∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = ∏ i, ((formInfinitesimalCharacter (S.f i) (if cj then ComplexEmbedding.conjugate p.embedding
      else p.embedding)).map (u - ·)).prod)
    (ν ν' : Measure (Dat k)) (d d' : Dat k → ℂ) (hSMw : Z.IsWhittakerSpectralMeasure Sg w ν d) (hSMΩ : Z.IsWhittakerSpectralMeasure Sg (cap p cj u w) ν' d')
    (F : Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) (hFe : ∃ M, ∀ x, ‖F x * e x‖ ≤ M) :
    ∫ x, F x * d' x ∂ν' = ∫ x, F x * e x * d x ∂ν := by
  obtain ⟨MF, hMF⟩ := hF.2
  obtain ⟨Me, hMe⟩ := hFe
  have hM0 : 0 ≤ MF := (norm_nonneg _).trans (hMF 0)
  have hI := fun n : ℕ => ident_A Z hr hKey hAF3 hComp hSp2 hXM j₃ hj₃ Sg L J₀ α κ hακ hG hex p cj u w B₀ B₁ hgΩ hgw hcw
    e he hprod ν ν' d d' hSMw hSMΩ F hF (n : ℝ)
  have hone : ∀ x, (∃ S, IsDatumOfIsobaricSum Sg r S x) → ∀ n : ℕ, ⌈‖e x‖⌉₊ ≤ n → gA Sg r e n x = 1 := by
    intro x hx n hn
    unfold gA
    rw [Set.indicator_of_mem (show x ∈ {x | ∃ S, IsDatumOfIsobaricSum Sg r S x} ∩ {x | ‖e x‖ ≤ (n : ℝ)} from
      ⟨hx, (Nat.le_ceil _).trans (Nat.cast_le.2 hn)⟩)]
  have lim1 : Tendsto (fun n : ℕ => ∫ x, F x * gA Sg r e n x * d' x ∂ν') atTop (𝓝 (∫ x, F x * d' x ∂ν')) := by
    haveI := hSMΩ.1
    refine tendsto_integral_of_dominated_convergence (fun _ => MF)
      (fun n => ((hF.1.mul (measurable_gA hXM Sg he _)).mul hSMΩ.2.1).aestronglyMeasurable) (integrable_const MF)
      (fun n => ae_of_all _ (fun x => ?_)) ?_
    · rw [norm_mul, norm_mul]
      calc ‖F x‖ * ‖gA Sg r e n x‖ * ‖d' x‖ ≤ MF * 1 * 1 :=
            mul_le_mul (mul_le_mul (hMF x) (norm_gA_le_one Sg r e _ x) (norm_nonneg _) hM0) (hSMΩ.2.2.1 x) (norm_nonneg _)
              (by positivity)
        _ = MF := by ring
    · filter_upwards [hSMΩ.2.2.2.1] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈‖e x‖⌉₊] with n hn
      rw [hone x hx n hn, mul_one]
  have lim2 : Tendsto (fun n : ℕ => ∫ x, F x * gA Sg r e n x * e x * d x ∂ν) atTop (𝓝 (∫ x, F x * e x * d x ∂ν)) := by
    haveI := hSMw.1
    refine tendsto_integral_of_dominated_convergence (fun _ => Me)
      (fun n => (((hF.1.mul (measurable_gA hXM Sg he _)).mul he).mul hSMw.2.1).aestronglyMeasurable) (integrable_const Me)
      (fun n => ae_of_all _ (fun x => ?_)) ?_
    · have hMe0 : 0 ≤ Me := (norm_nonneg _).trans (hMe x)
      rw [show F x * gA Sg r e n x * e x * d x = (F x * e x) * (gA Sg r e n x * d x) by ring,
        norm_mul (F x * e x), norm_mul (gA Sg r e n x)]
      calc ‖F x * e x‖ * (‖gA Sg r e n x‖ * ‖d x‖) ≤ Me * (1 * 1) :=
            mul_le_mul (hMe x) (mul_le_mul (norm_gA_le_one Sg r e _ x) (hSMw.2.2.1 x) (norm_nonneg _) zero_le_one)
              (by positivity) hMe0
        _ = Me := by ring
    · filter_upwards [hSMw.2.2.2.1] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈‖e x‖⌉₊] with n hn
      rw [hone x hx n hn, mul_one]
  exact tendsto_nhds_unique lim1 (lim2.congr (fun n => (hI n).symm))

lemma main (hCap : CapReg) (hSpaceStableUnderDerivatives : SpaceStableUnderDerivatives) (hIBP : CapelliIntegrationByParts) (hComp : Comp) (hAG : ApproximateIdentityWithVectors) (hKey : Key) (hAF3 : EigenfunctionInfiniteCenterAlt)
    (hXM : IsobaricDataBorel) (hSp2 : BilinearSpectralMeasure) (uniformSliceProperty : SMa') : SMc' := by
  intro k _ _ r Z hr
  obtain ⟨j₂, hj₂⟩ := hCap hSpaceStableUnderDerivatives k r Z hr
  obtain ⟨j₃, hj₃⟩ := hIBP k r Z hr
  obtain ⟨j₀, hj₀⟩ := hAG k r Z hr
  obtain ⟨j₁, C₁, hj₁⟩ := uniformSliceProperty k r Z hr
  refine ⟨max (max j₀ j₁) j₃ + j₂, ?_⟩
  intro Sg w L B p cj u e ν d ν' d' hU hH hL hLev hSob J τ
  obtain ⟨C, hC0, hCr⟩ := hj₂ p cj u
  have hSob' : Z.Sob (max (max j₀ j₁) j₃ + j₂) (max B 0) w := sobolevBound_mono hSob le_rfl (le_max_left _ _)
  obtain ⟨hΩH, hΩL, hΩS⟩ := hCr Sg w L (max (max j₀ j₁) j₃) (max B 0) hH hLev (le_max_right _ _) hSob'
  refine ⟨hΩH, ?_⟩
  intro he hprod hSMw hSMΩ F hFm hFb hFe
  obtain ⟨α, κ, hακ, hG⟩ := hj₀ _ (le_trans (le_max_left _ _) (le_max_left _ _)) Sg L hL hU
  have hex : ∀ (v : RamanujanSelberg.G k r → ℂ) (B' : ℝ), Good Z Sg (max (max j₀ j₁) j₃) L B' v → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg v ν d := by
    intro v B' hg
    obtain ⟨ν, d, h, -⟩ := (hj₁ Sg v L B' hU hg.1 hL hg.2.1 hg.2.2.1
      (sobolevBound_mono hg.2.2.2 (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl)).1
    exact ⟨ν, d, h⟩
  exact ident Z hr hKey hAF3 hComp hSp2 hXM j₃ hj₃ Sg L _ α κ hακ hG hex p cj u w (C * max B 0) (max B 0)
    ⟨hΩH, hΩL, mul_nonneg hC0 (le_max_right _ _), hΩS⟩
    ⟨hH, hLev, le_max_right _ _, sobolevBound_mono hSob' (Nat.le_add_right _ _) le_rfl⟩
    (differentiable_order_of_sobolevBound hSob (by omega)) e he hprod ν ν' d d' hSMw hSMΩ F ⟨hFm, hFb⟩ hFe

end ArtinGaloisProofs.CapelliSmoothing

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.J ArtinGalois.BaseChangeLemmaOfInputs.ThirdSpectralMeasureComparison ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.XApprG
  intro hCap hIBP hComp hAG hSubgroupTreeOfCharts hKey hAF3 hXM hSp2 hA0 hAppr hSpaceStableUnderDerivatives hS3 uniformSliceProperty
  exact ArtinGaloisProofs.CapelliSmoothing.main hCap hSpaceStableUnderDerivatives hIBP hComp (hAG hAppr uniformSliceProperty hSp2 hS3) hKey hAF3 hXM hSp2 uniformSliceProperty
