import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.AverageAlmostEverywhere
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitAveragedDensity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.SplitPairEmbedding

theorem ae_step (uniformSliceProperty : SMa') (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (hr : 0 < r) (Z : Fix k r)
    (S₀ T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (hhyp : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses Z (uniformSliceProperty k r Z hr).choose S₀ T h₀)
    (ν₀ : Measure (Dat k)) [IsFiniteMeasure ν₀] (K : Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ)
    (hInt : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z S₀ T h₀ ν₀ K) (f₁ f₂ : GT T r → ℂ)
    (hf₁ : IsLocallyConstant f₁) (hs₁ : HasCompactSupport f₁) (hf₂ : IsLocallyConstant f₂) (hs₂ : HasCompactSupport f₂)
    (hspec : ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure S₀ (Z.P fun g => h₀ g * f₁ (prT T g)) ν d →
      Z.IsWhittakerSpectralMeasure S₀ (Z.P fun g => h₀ g * f₂ (prT T g)) ν' d' → ∀ F : Dat k → ℂ, IsBoundedMeasurable₃ F →
      ∫ x, F x * d' x ∂ν' = ∫ x, F x * d x ∂ν) :
    ∀ᵐ x ∂ν₀, K x f₁ = K x f₂ := by
  obtain ⟨C, hj⟩ := (uniformSliceProperty k r Z hr).choose_spec
  obtain ⟨-, hUnr, -, -, hall, -⟩ := hhyp
  have ex : ∀ f : GT T r → ℂ, IsLocallyConstant f → HasCompactSupport f →
      ∃ ν d, Z.IsWhittakerSpectralMeasure S₀ (Z.P fun g => h₀ g * f (prT T g)) ν d := fun f hf hs => by
    obtain ⟨L, B, hL, hB, hIn, hLev, hSob, -⟩ := hall f hf hs
    obtain ⟨⟨ν, d, hsm, -⟩, -⟩ := hj S₀ _ L B hUnr hIn hL hLev hB hSob
    exact ⟨ν, d, hsm⟩
  obtain ⟨ν, d, h1⟩ := ex f₁ hf₁ hs₁
  obtain ⟨ν', d', h2⟩ := ex f₂ hf₂ hs₂
  obtain ⟨i1, e1⟩ := hInt f₁ hf₁ hs₁ ν d h1
  obtain ⟨i2, e2⟩ := hInt f₂ hf₂ hs₂ ν' d' h2
  refine ae_eq_of_integral_boundedMeasurable_mul_eq ν₀ _ _ i1 i2 fun F hF => ?_
  rw [← e1 F hF, ← e2 F hF, hspec ν d ν' d' h1 h2 F hF]

section main
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r' : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)

include he hes in
theorem ae_average_eq (uniformSliceProperty : SMa') (hRA : RightAvg)
    (hψw : (g.Z (r' + 1)).ψl (g.Qs v h).w = (g.Qs v h).D.ψ)
    (hψb : ((g.Z (r' + 1)).ψl (conjOf (g.Qs v h).w)).compAddMonoidHom e.symm.toAddMonoidHom = (g.Qs v h).D.ψ⁻¹)
    (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ)
    (hhA : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) (uniformSliceProperty k (r' + 1) (g.Z (r' + 1)) (Nat.succ_pos r')).choose S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀)
    (hhB : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) (hRA k (r' + 1) (g.Z (r' + 1)) (Nat.succ_pos r')).choose S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀)
    (ν₀ : Measure (Dat k)) [IsFiniteMeasure ν₀]
    (K : Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hInt : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K)
    (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (hf : IsLocallyConstant f) (hs : HasCompactSupport f)
    (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K)) (P0 : Subgroup ((g.Qs v h).x.G (r' + 1)))
    (ψ0 : (g.Qs v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qs v h).x.G (r' + 1)))
    (hP1 : IsCompactMirabolicDatum (g.Qs v h).D.ψ V₀ P0 ψ0) (hP2 : IsCompactMirabolicDatum (g.Qs v h).D.ψ⁻¹ V₀ P0 (fun g => (ψ0 g)⁻¹))
    (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (hinv : ∀ y (κ₁ κ₂ : (g.Qs v h).x.G (r' + 1)), κ₁ ∈ P0 → κ₂ ∈ P0 → κ₁.val ∈ V₀ → κ₂.val ∈ V₀ →
      f (y * splitPlacePoint g v h e κ₁ κ₂) = f y) :
    ∀ᵐ x ∂ν₀, K x f = K x (av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 f)) := by
  have hn : 0 < r' + 1 := Nat.succ_pos r'
  obtain ⟨u₁, c, -, -, hcV, hcP, -⟩ := hP1.2.2.2.1 1 P0.one_mem
  obtain ⟨hF1l, hF1s⟩ := fstAverage_locallyConstant_compactSupport g v h e he hes μ0 ψ0 P0 hP1.1 hH.2.1 f hf hs
  obtain ⟨hF2l, hF2s⟩ := sndAverage_locallyConstant_compactSupport g v h e he hes μ0 ψ0 P0 hP1.1 hH.2.1 _ hF1l hF1s
  have step1 : ∀ᵐ x ∂ν₀, K x f = K x (av1 g v h e μ0 ψ0 f) := by
    refine ae_step uniformSliceProperty k (r' + 1) hn (g.Z (r' + 1)) S₀ _ h₀ hhA ν₀ K hInt f _ hf hs hF1l hF1s ?_
    have hj := (hRA k (r' + 1) (g.Z (r' + 1)) hn).choose_spec
    obtain ⟨hT, hUnr, hmeas, hh0, hall, -⟩ := hhB
    have hP1' : IsCompactMirabolicDatum ((g.Z (r' + 1)).ψl (i1 g v h).1) (QuotientNeighbourhood P0 V₀) P0 ψ0 := by
      show IsCompactMirabolicDatum ((g.Z (r' + 1)).ψl (g.Qs v h).w) (QuotientNeighbourhood P0 V₀) P0 ψ0
      rw [hψw]; exact isCompactMirabolicDatum_Vq _ V₀ P0 ψ0 hP1
    have hinv1 : ∀ y (κ : (LocalCorrespondence.lf (i1 g v h).1).G (r' + 1)), κ.val ∈ QuotientNeighbourhood P0 V₀ → κ ∈ P0 →
        f (Function.update y (i1 g v h) (y (i1 g v h) * κ)) = f y := fun y κ hκV hκP => by
      rw [update_fst_mul_eq_mul_embS g v h e]
      exact (inv_single g v h e P0 V₀ f hinv c hcP hcV κ hκV y).1
    have := hj S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ (i1 g v h) (QuotientNeighbourhood P0 V₀) P0 ψ0 μ0 f hT hUnr hmeas hh0 hP1' hH hf hs hinv1 hall
    have hfun : (fun y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) =>
        ∫ p : (LocalCorrespondence.lf (i1 g v h).1).G (r' + 1), (ψ0 p)⁻¹ * f (Function.update y (i1 g v h) (y (i1 g v h) * p)) ∂μ0) =
        av1 g v h e μ0 ψ0 f := by
      funext y; unfold av1
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      exact congrArg (fun z => (ψ0 p)⁻¹ * f z) (update_fst_mul_eq_mul_embS g v h e y p)
    exact fun ν d ν' d' h1 h2 F hF => this ν d ν' d' h1 (by rw [← hfun] at h2; exact h2) F hF
  have step2 : ∀ᵐ x ∂ν₀, K x (av1 g v h e μ0 ψ0 f) = K x (av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 f)) := by
    refine ae_step uniformSliceProperty k (r' + 1) hn (g.Z (r' + 1)) S₀ _ h₀ hhA ν₀ K hInt _ _ hF1l hF1s hF2l hF2s ?_
    have hj := (hRA k (r' + 1) (g.Z (r' + 1)) hn).choose_spec
    obtain ⟨hT, hUnr, hmeas, hh0, hall, -⟩ := hhB
    have hψbb : ((g.Qs v h).D.ψ⁻¹).compAddMonoidHom e.symm.symm.toAddMonoidHom =
        (g.Z (r' + 1)).ψl (i2 g v h).1 := by
      rw [← hψb]; ext a; simp; rfl
    have hPb := isCompactMirabolicDatum_tr e.symm hes he _ _ _ _ (isCompactMirabolicDatum_Vq _ V₀ P0 _ hP2)
    rw [hψbb] at hPb
    have hHb := haarOnSubgroup_map e.symm hes he P0 μ0 hH
    have memP : ∀ κ, κ ∈ P0.map (Φe (n := r' + 1) e.symm).toMonoidHom ↔ (Φe e.symm).symm κ ∈ P0 := by
      intro κ; rw [Subgroup.mem_map_equiv]
    have hinv2 : ∀ y (κ : (LocalCorrespondence.lf (i2 g v h).1).G (r' + 1)),
        κ.val ∈ {M : Matrix (Fin (r' + 1)) (Fin (r' + 1)) (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K | M.map e.symm.symm ∈ QuotientNeighbourhood P0 V₀} →
        κ ∈ P0.map (Φe (n := r' + 1) e.symm).toMonoidHom →
        av1 g v h e μ0 ψ0 f (Function.update y (i2 g v h) (y (i2 g v h) * κ)) = av1 g v h e μ0 ψ0 f y :=
      fun y κ hκV hκP => by
        rw [update_snd_mul_eq_mul_embS_map g v h e]
        have hκ0 : (Φe e.symm).symm κ ∈ P0 := (memP κ).1 hκP
        refine fstAverage_invariant_snd g v h e μ0 ψ0 f _ (fun y' => ?_) y
        exact (inv_single g v h e P0 V₀ f hinv c hcP hcV ((Φe e.symm).symm κ) hκV y').2
    have := hj S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ (i2 g v h) _ _ _ _ (av1 g v h e μ0 ψ0 f) hT hUnr hmeas hh0 hPb hHb
      hF1l hF1s hinv2 hall
    have hfun : (fun y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) => ∫ p : (LocalCorrespondence.lf (i2 g v h).1).G (r' + 1),
        ((fun g => (ψ0 g)⁻¹) ((Φe e.symm).symm p))⁻¹ *
        av1 g v h e μ0 ψ0 f (Function.update y (i2 g v h) (y (i2 g v h) * p)) ∂(μ0.map (Φm e.symm hes he))) =
        av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 f) := by
      funext y
      refine (int_tr e.symm hes he μ0 _).trans ?_
      unfold av2
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [MulEquiv.symm_apply_apply, inv_inv]
      exact congrArg (fun z => ψ0 q * av1 g v h e μ0 ψ0 f z) ((update_snd_mul_eq_mul_embS_map g v h e y (Φe e.symm q)).trans
        (congrArg (fun c => y * splitPlacePoint g v h e 1 c) (map_map_e g v h e q)))
    exact fun ν d ν' d' h1 h2 F hF => this ν d ν' d' h1 (by rw [← hfun] at h2; exact h2) F hF
  filter_upwards [step1, step2] with x h1 h2
  rw [h1, h2]
end main
end ArtinGaloisProofs.SplitAveragedDensity
