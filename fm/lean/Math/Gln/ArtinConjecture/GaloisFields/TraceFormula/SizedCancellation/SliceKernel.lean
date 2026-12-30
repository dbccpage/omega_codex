import Gln.ArtinConjecture.GaloisFields.TraceFormula.SizedCancellation.SliceReading
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SizedCancellation.Kernels
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.OneSliceClass
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SizedSliceKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGaloisProofs.SliceClassKernel

def RegAt {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ D : FiniteLocalData g n, ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D →
  ∀ (t : ValuationSlice k) (Tf : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ) (H : GT Tf (r' + 1) → ℂ),
    ArtinGalois.SliceCentralCharacter.slice g (2 * n + 1) (r' + 1) (S.Φa * D.Φ) M t = (fun a => h₀ a * H (prT Tf a)) →
    (∀ w ∈ Tf, ∀ y a, h₀ (a * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ a) → (∃ y, H y ≠ 0) →
    ∃ Sg, ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder (g.Z (r' + 1)) M Sg Tf h₀

section kspec
open ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound
def SplitSpectralKernelSobolev {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (r' : ℕ) (M : ℝ) (rr : LocalCorrespondence.Rec) : Prop :=
  ∀ (v : (places k).V) (h : (places k).split v) (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ),
    (∀ j : ℕ, (j : ℝ) ≤ M → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) j S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀) →
  ∀ (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (K : ArtinGalois.Pair.Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ),
    IsFiniteMeasure ν₀ → (∀ f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant f → HasCompactSupport f →
      Measurable fun x => K x f) → (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x) →
    ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K →
  ∀ e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K, Continuous e → Continuous e.symm → (∀ y, ‖e y‖ = ‖y‖) →
    (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) →
  ∀ μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), μ.IsHaarMeasure → μ.IsMulRightInvariant →
  ∀ (ι : Type) [Countable ι] (hF : ι → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ),
    (∀ i, IsLocallyConstant (hF i) ∧ HasCompactSupport (hF i)) →
  ∀ (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K)) (P0 : Subgroup ((g.Qs v h).x.G (r' + 1)))
    (ψ0 : (g.Qs v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qs v h).x.G (r' + 1))),
    IsCompactMirabolicDatum (g.Qs v h).D.ψ V₀ P0 ψ0 → IsCompactMirabolicDatum (g.Qs v h).D.ψ⁻¹ V₀ P0 (fun g => (ψ0 g)⁻¹) → IsHaarProbabilityOnSubgroup P0 μ0 →
    (∀ i y (κ₁ κ₂ : (g.Qs v h).x.G (r' + 1)), κ₁ ∈ P0 → κ₂ ∈ P0 → κ₁.val ∈ V₀ → κ₂.val ∈ V₀ →
      hF i (y * splitPlacePoint g v h e κ₁ κ₂) = hF i y) →
  ∀ᵐ x ∂ν₀, ∀ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1)) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1)),
    IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb) →
    IsConjugateTransport₂ σb σ₂ → σ₁.Generic → σb.Generic → σ₂.Generic →
    ∃ (C : ℂ) (W₁ W₂ : (g.Qs v h).x.G (r' + 1) → ℂ), W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹ ∧ W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ ∧
      SpecialD (g.Qs v h).D V₀ W₁ ∧ SpecialD (g.Qs v h).D V₀ W₂ ∧ IsLocallyConstant W₁ ∧ IsLocallyConstant W₂ ∧
      ∀ i, K x (hF i) = C * ∫ y, hF i y * (W₁ (y ⟨_, split_place_mem_placesAbove g v h⟩) *
        W₂ (Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, conjOf_split_place_mem_placesAbove g v h⟩))) ∂μ

def InertSpectralKernelSobolev {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (r' : ℕ) (M : ℝ) (rr : LocalCorrespondence.Rec) : Prop :=
  ∀ (v : (places k).V) (h : ¬ (places k).split v) (S₀ : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ),
    (∀ j : ℕ, (j : ℝ) ≤ M → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) j S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀) →
  ∀ (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (K : ArtinGalois.Pair.Dat k → (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ),
    IsFiniteMeasure ν₀ → (∀ f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ, IsLocallyConstant f → HasCompactSupport f →
      Measurable fun x => K x f) → (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x) →
    ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K →
  ∀ μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), μ.IsHaarMeasure → μ.IsMulRightInvariant →
  ∀ (ι : Type) [Countable ι] (hF : ι → GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ),
    (∀ i, IsLocallyConstant (hF i) ∧ HasCompactSupport (hF i)) →
  ∀ (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (P0 : Subgroup ((g.Qi v h).x.G (r' + 1)))
    (ψ0 : (g.Qi v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qi v h).x.G (r' + 1))),
    IsCompactMirabolicDatum (g.Qi v h).Dx.ψ V₀ P0 ψ0 → IsHaarProbabilityOnSubgroup P0 μ0 →
    (∀ i y (κ : (g.Qi v h).x.G (r' + 1)), κ ∈ P0 → κ.val ∈ V₀ → hF i (y * inertPlacePoint g v h κ) = hF i y) →
  ∀ᵐ x ∂ν₀, ∀ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x →
    ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1), IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ') → σ'.Generic →
    ∃ (C : ℂ) (W' : (g.Qi v h).x.G (r' + 1) → ℂ), W' ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ ∧ SpecialD (g.Qi v h).Dx V₀ W' ∧
      IsLocallyConstant W' ∧
      ∀ i, K x (hF i) = C * ∫ y, hF i y * W' (y ⟨_, inert_place_mem_placesAbove g v h⟩) ∂μ
end kspec

section keru
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem sizedGlobalSliceKernel_at_class (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) (hr : 2 * (r' + 1) < 2 * n + 1)
    (Gf : GlobalRankProperties (g.Z (r' + 1))) (hjS : (Gf.jS : ℝ) ≤ M) (hjA : (Gf.jA : ℝ) ≤ M) (hjT : (Gf.jT : ℝ) ≤ M)
    (hjM : (Gf.jM : ℝ) ≤ M) (hFP : SliceFactorisationAtPlace T gc g n O κ Tw S M r') (hRg : RegAt T gc g n O κ Tw S M r')
    (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hBL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc) (hTD : ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3) (hPE : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists)
    (hHP : ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx)
    (hDX : ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2) (hTr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hCk : WeilDeligneDictionary.Checks) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents) (hPL : PsiLoc)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) (hKS : SplitSpectralKernelSobolev g r' M rr) (hKI : InertSpectralKernelSobolev g r' M rr)
    (P : Finset (places k).V) (v : (places k).V) (D D' : FiniteLocalData g n) (hzD : ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D) (hzD' : ArtinGalois.AutomorphicHeckeAnalysis.L13.Sized D') (hv : v ∈ P) (hD : D.IsAdmissibleLocalData₂) (hD' : D'.IsAdmissibleLocalData₂)
    (hA : ∀ w ≠ v, D.AgreeAtPlace₂ D' w) (hb : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D) (hb' : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D') (c : Cf (base T) (r' + 1))
    (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ)
    (hok : HasSummableSliceSpectralData g (r' + 1) (S.Φa * D.Φ) M P Sg ν d) (hok' : HasSummableSliceSpectralData g (r' + 1) (S.Φa * D'.Φ) M P Sg' ν' d')
    (u : ValuationSlice k) (hu : ∀ w ∈ u.support, w ∈ P) (hu0 : u v = 0) :
    ∃ (S₀ : Finset (RamanujanSelberg.Pl k)) (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (ℓ ℓ' : ℤ → ArtinGalois.Pair.Dat k → ℂ)
      (κ₀ LD LD' : ArtinGalois.Pair.Dat k → ℂ),
      SlicePeriodAtClass c v u Sg ν d S₀ ν₀ ℓ ∧ SlicePeriodAtClass c v u Sg' ν' d' S₀ ν₀ ℓ' ∧
      ∀ᵐ x ∂ν₀, HasSum (fun j => ℓ j x) (κ₀ x * LD x) ∧ HasSum (fun j => ℓ' j x) (κ₀ x * LD' x) ∧
        ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
          (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) ∧
          (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) := by
  obtain ⟨h₀, hD₀, hD₀', j₀, μ, hTinv, hμH, hμR, hprod, hprod', -, hprops, hsplit, hinert⟩ :=
    hFP P v D D' hv hD hD' hA hb hb' u hu hu0
  by_cases hz : ∀ j y, hD₀ j y = 0 ∧ hD₀' j y = 0
  · have z1 : ∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D.Φ) M (u + Finsupp.single v j) = fun _ => 0 := by
      intro j; rw [hprod j]; funext a; rw [(hz j _).1, mul_zero]
    have z2 : ∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D'.Φ) M (u + Finsupp.single v j) = fun _ => 0 := by
      intro j; rw [hprod' j]; funext a; rw [(hz j _).2, mul_zero]
    exact ⟨∅, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      slicePeriodAtClass_zero g Gf _ M c v u Sg ν d hok.1 z1 ∅, slicePeriodAtClass_zero g Gf _ M c v u Sg' ν' d' hok'.1 z2 ∅, ae_zero' _⟩
  obtain ⟨j₁, hj₁⟩ := not_forall.mp hz
  obtain ⟨y₁, hnz⟩ := not_forall.mp hj₁
  have hreg0 : ∃ S₀, ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder (g.Z (r' + 1)) M S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ := by
    by_cases h1 : hD₀ j₁ y₁ = 0
    · exact hRg D' hzD' (u + Finsupp.single v j₁) _ h₀ (hD₀' j₁) (hprod' j₁) hTinv ⟨y₁, fun h2 => hnz ⟨h1, h2⟩⟩
    · exact hRg D hzD (u + Finsupp.single v j₁) _ h₀ (hD₀ j₁) (hprod j₁) hTinv ⟨y₁, h1⟩
  obtain ⟨S₀, hreg⟩ := hreg0
  have hHyp : ∀ j : ℕ, (j : ℝ) ≤ M → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) j S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ := fun j hj =>
    ⟨hreg.1, hreg.2.1, hreg.2.2.1, hTinv, hreg.2.2.2.1 j hj, hreg.2.2.2.2⟩
  obtain ⟨ν₀, Kx, hfin, hKm, hX0, hKi⟩ := Gf.spectralMeasure_kernel S₀ _ h₀ (hHyp Gf.jM hjM)
  obtain ⟨hspu, hs1⟩ := sized_slicePeriodAtClass_of_factorisation g Gf _ M c hv hu Sg ν d hok.1 hok.2 h₀ hD₀ hprod (fun j => (hprops j).1)
    (fun j => (hprops j).2.1) hreg hjS hjA hjT hX0 hKm hKi
  obtain ⟨hspu', hs2⟩ := sized_slicePeriodAtClass_of_factorisation g Gf _ M c hv hu Sg' ν' d' hok'.1 hok'.2 h₀ hD₀' hprod' (fun j => (hprops j).2.2.1)
    (fun j => (hprops j).2.2.2) hreg hjS hjA hjT hX0 hKm hKi
  have hF : ∀ i, IsLocallyConstant (Sum.elim hD₀ hD₀' i) ∧ HasCompactSupport (Sum.elim hD₀ hD₀' i) := by
    rintro (j | j)
    · exact ⟨(hprops j).1, (hprops j).2.1⟩
    · exact ⟨(hprops j).2.2.1, (hprops j).2.2.2⟩
  obtain ⟨bs, bi⟩ := hBL hCS k g n v D hD hb
  obtain ⟨bs', bi'⟩ := hBL hCS k g n v D' hD' hb'
  have hTD' := hTD k g n r' v D D' hr hD hD' bs bi bs' bi'
  have hDXi := hDX.2 hTr hCk k g v r'
  have hae : ∀ᵐ x ∂ν₀, ∃ κ₀ L L' : ℂ, HasSum (fun j => Kx x (hD₀ j)) (κ₀ * L) ∧
      HasSum (fun j => Kx x (hD₀' j)) (κ₀ * L') ∧ ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
        (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St L L') ∧
        (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St L L') := by
    by_cases h : (places k).split v
    · obtain ⟨e, c₀, hc₀, he, hes, hiso, hek, ⟨VF, hVF, -, -, hinvF⟩, hlk⟩ := hsplit h
      obtain ⟨VT, ω, ω', E, E', hVTF, hVT, hVTc, hVTm, hH, hH', hT, hU, hlev, hu1, hT', hU', hlev', hu1'⟩ :=
        hTD'.1 h VF hVF
      have hψ := (hPL _ (r' + 1) (g.Z (r' + 1))).1 (g.Qs v h).w
      rw [(hPC k g (r' + 1) v).1 h |>.2.1] at hψ
      obtain ⟨V₀, P0, ψ0, hV₀T, hV₀, hV₀c, hV₀m, hP1, hP2⟩ := hPE _ _ hψ.1 hψ.2 r' VT hVT hVTc hVTm
      obtain ⟨μ0, hμ0⟩ := hHP _ (r' + 1) P0 hP1.1
      have hinv : ∀ (i : ℤ ⊕ ℤ) y (κ₁ κ₂ : (g.Qs v h).x.G (r' + 1)), κ₁ ∈ P0 → κ₂ ∈ P0 → κ₁.val ∈ V₀ →
          κ₂.val ∈ V₀ → Sum.elim hD₀ hD₀' i (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) = Sum.elim hD₀ hD₀' i y := by
        intro i y κ₁ κ₂ h1 h2 h3 h4
        rcases i with j | j
        · exact (hinvF j y κ₁ κ₂ (hVTF (hV₀T h3)) (hVTF (hV₀T h4)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h2))
            (det_norm_one P0 hP1.1 h1) (det_norm_one P0 hP1.1 h2)).1
        · exact (hinvF j y κ₁ κ₂ (hVTF (hV₀T h3)) (hVTF (hV₀T h4)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h2))
            (det_norm_one P0 hP1.1 h1) (det_norm_one P0 hP1.1 h2)).2
      have hK := hKS v h S₀ h₀ hHyp ν₀ Kx hfin hKm hX0 hKi e he hes hiso hek μ hμH hμR (ℤ ⊕ ℤ)
        (Sum.elim hD₀ hD₀') hF V₀ P0 ψ0 μ0 hP1 hP2 hμ0 hinv
      exact ae_localSeries_split g n r' M v h D D' a ε rr hL hD₀ hD₀' μ e he c₀ hlk
        (fun St x hX => (hDXi St S₀ x hX a ε rr hL).1 h) VT V₀ hV₀T hV₀ hV₀c hV₀m ω ω' E E' hH hH' hT hU hlev hu1
        hT' hU' hlev' hu1' hX0 hs1 hs2 hK
    · obtain ⟨c₀, hc₀, ⟨VF, hVF, -, -, hinvF⟩, hlk⟩ := hinert h
      obtain ⟨VT, ω, ω', E, E', hVTF, hVT, hVTc, hVTm, hH, hH', hT, hU, hlev, hu1, hT', hU', hlev', hu1'⟩ :=
        hTD'.2 h VF hVF
      have hψ := (hPL _ (r' + 1) (g.Z (r' + 1))).1 (g.Qi v h).w
      rw [(hPC k g (r' + 1) v).2 h] at hψ
      obtain ⟨V₀, P0, ψ0, hV₀T, hV₀, hV₀c, hV₀m, hP1, -⟩ := hPE _ _ hψ.1 hψ.2 r' VT hVT hVTc hVTm
      obtain ⟨μ0, hμ0⟩ := hHP _ (r' + 1) P0 hP1.1
      have hinv : ∀ (i : ℤ ⊕ ℤ) y (κ₁ : (g.Qi v h).x.G (r' + 1)), κ₁ ∈ P0 → κ₁.val ∈ V₀ →
          Sum.elim hD₀ hD₀' i (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h κ₁) = Sum.elim hD₀ hD₀' i y := by
        intro i y κ₁ h1 h3
        rcases i with j | j
        · exact (hinvF j y κ₁ (hVTF (hV₀T h3)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (det_norm_one P0 hP1.1 h1)).1
        · exact (hinvF j y κ₁ (hVTF (hV₀T h3)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (det_norm_one P0 hP1.1 h1)).2
      have hK := hKI v h S₀ h₀ hHyp ν₀ Kx hfin hKm hX0 hKi μ hμH hμR (ℤ ⊕ ℤ)
        (Sum.elim hD₀ hD₀') hF V₀ P0 ψ0 μ0 hP1 hμ0 hinv
      exact ae_localSeries_inert g n r' M v h D D' a ε rr hL hD₀ hD₀' μ c₀ hlk
        (fun St x hX => (hDXi St S₀ x hX a ε rr hL).2 h) VT V₀ hV₀T hV₀ hV₀c hV₀m ω ω' E E' hH hH' hT hU hlev hu1
        hT' hU' hlev' hu1' hX0 hs1 hs2 hK
  obtain ⟨fκ, fL, fL', hfa⟩ := choose_ae hae
  exact ⟨S₀, ν₀, fun j x => Kx x (hD₀ j), fun j x => Kx x (hD₀' j), fκ, fL, fL', hspu, hspu', hfa⟩
end keru

section kers
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem sizedGlobalSliceKernel_of_factorisation (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) (hr : 2 * (r' + 1) < 2 * n + 1)
    (Gf : GlobalRankProperties (g.Z (r' + 1))) (hjS : (Gf.jS : ℝ) ≤ M) (hjA : (Gf.jA : ℝ) ≤ M) (hjT : (Gf.jT : ℝ) ≤ M)
    (hjM : (Gf.jM : ℝ) ≤ M) (hFP : SliceFactorisationAtPlace T gc g n O κ Tw S M r') (hRg : RegAt T gc g n O κ Tw S M r')
    (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hBL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc) (hTD : ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3) (hPE : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists)
    (hHP : ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx)
    (hDX : ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2) (hTr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hCk : WeilDeligneDictionary.Checks) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents) (hPL : PsiLoc)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) (hKS : SplitSpectralKernelSobolev g r' M rr) (hKI : InertSpectralKernelSobolev g r' M rr) :
    SizedGlobalSliceKernel T gc g n O κ Tw S M r' := by
  intro P v D D' hzD hzD' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  have hper : ∀ u : ValuationSlice k, ∃ (S₀ : Finset (RamanujanSelberg.Pl k)) (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (ℓ ℓ' : ℤ → ArtinGalois.Pair.Dat k → ℂ)
      (κ₀ LD LD' : ArtinGalois.Pair.Dat k → ℂ),
      ((∀ w ∈ u.support, w ∈ P) → u v = 0 → SlicePeriodAtClass c v u Sg ν d S₀ ν₀ ℓ ∧ SlicePeriodAtClass c v u Sg' ν' d' S₀ ν₀ ℓ') ∧
      ∀ᵐ x ∂ν₀, HasSum (fun j => ℓ j x) (κ₀ x * LD x) ∧ HasSum (fun j => ℓ' j x) (κ₀ x * LD' x) ∧
        ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
          (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) ∧
          (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) := by
    intro u
    by_cases hg : (∀ w ∈ u.support, w ∈ P) ∧ u v = 0
    · obtain ⟨S₀, ν₀, ℓ, ℓ', κ₀, LD, LD', h1, h2, h3⟩ := sizedGlobalSliceKernel_at_class T gc g n O κ Tw S M r' hr Gf hjS hjA hjT hjM hFP hRg hCS hBL hTD hPE
        hHP hDX hTr hCk hPC hPL a ε rr hL hKS hKI P v D D' hzD hzD' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok' u hg.1 hg.2
      exact ⟨S₀, ν₀, ℓ, ℓ', κ₀, LD, LD', fun _ _ => ⟨h1, h2⟩, h3⟩
    · exact ⟨∅, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun h1 h2 => absurd ⟨h1, h2⟩ hg, ae_zero' _⟩
  choose S₀ ν₀ ℓ ℓ' κ₀ LD LD' hsp using hper
  exact ⟨S₀, ν₀, κ₀, LD, LD', ℓ, ℓ', fun u hu hu0 => ((hsp u).1 hu hu0).1, fun u hu hu0 => ((hsp u).1 hu hu0).2,
    fun u => (hsp u).2⟩
end kers

end ArtinGaloisProofs.SizedSliceKernel
