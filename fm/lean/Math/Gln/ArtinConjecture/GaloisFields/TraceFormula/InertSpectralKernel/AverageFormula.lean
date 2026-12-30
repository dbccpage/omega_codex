import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertSpectralKernel.HaarTransport
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertKernelAdjoint
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.InertLocalGlobalComparison

variable {k : Fld} [NumberField k] [IsCMField k]

def inertMirabolicAverage₂ (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {n : ℕ} (μ0 : Measure ((g.Qi v h).x.G n))
    (ψ0 : (g.Qi v h).x.G n → ℂ) (hT : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n → ℂ) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n) : ℂ :=
  ∫ p, (ψ0 p)⁻¹ * hT (Function.update y ⟨_, inert_place_mem_placesAbove g v h⟩ (y ⟨_, inert_place_mem_placesAbove g v h⟩ * p)) ∂μ0

theorem inertMirabolicAverage_eq (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {n : ℕ} (μ0 : Measure ((g.Qi v h).x.G n))
    (ψ0 : (g.Qi v h).x.G n → ℂ) (hT : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n → ℂ) :
    inertMirabolicAverage₂ g v h μ0 ψ0 hT = fun y => characterAverageAdjoint μ0 ψ0 (fun a => hT (E g v h n a)) ((E g v h n).symm y) := by
  funext y
  unfold inertMirabolicAverage₂ characterAverageAdjoint
  congr 1; funext p
  rw [update_eq_inertEquiv]; rfl

def NormalizedLevelWhittaker (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {n : ℕ}
    (L : (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n → ℂ) →ₗ[ℂ] ℂ) (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n))
    (U : Subgroup ((g.Qi v h).x.G n)) (a : (g.Qi v h).x.G n) : ℂ :=
  ((μ (U.map (E g v h n).toMulEquiv.toMonoidHom : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n))).toReal)⁻¹ *
    L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (U.map (E g v h n).toMulEquiv.toMonoidHom) (E g v h n a))

theorem isOpen_map_inertEquiv (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {n : ℕ}
    (U : Subgroup ((g.Qi v h).x.G n)) (hU : IsOpen (U : Set ((g.Qi v h).x.G n))) :
    IsOpen ((U.map (E g v h n).toMulEquiv.toMonoidHom : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)) :
      Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)) := by
  rw [Subgroup.coe_map]; exact (E g v h n).toHomeomorph.isOpenMap _ hU

theorem isCompact_map_inertEquiv (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {n : ℕ}
    (U : Subgroup ((g.Qi v h).x.G n)) (hU : IsCompact (U : Set ((g.Qi v h).x.G n))) :
    IsCompact ((U.map (E g v h n).toMulEquiv.toMonoidHom : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)) :
      Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)) := by
  rw [Subgroup.coe_map]; exact hU.image (E g v h n).continuous

theorem loc_formula (hAvg : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.InvariantSumOfCosetIndicators) (hAdj : LocAdjP)
    (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r' : ℕ)
    (σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1)) (L : (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) →ₗ[ℂ] ℂ)
    (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) [μ.IsHaarMeasure]
    (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (P0 : Subgroup ((g.Qi v h).x.G (r' + 1)))
    (ψ0 : (g.Qi v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qi v h).x.G (r' + 1)))
    (hPc : IsCompactMirabolicDatum (g.Qi v h).Dx.ψ V₀ P0 ψ0) (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (hWh : ∀ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)), IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      (fun a => L (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (E g v h (r' + 1) a))) ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹)
    (U : Subgroup ((g.Qi v h).x.G (r' + 1))) (hUo : IsOpen (U : Set ((g.Qi v h).x.G (r' + 1))))
    (hUc : IsCompact (U : Set ((g.Qi v h).x.G (r' + 1)))) (hN : ∀ p ∈ P0, ∀ u ∈ U, p⁻¹ * u * p ∈ U)
    (hE : (g.Qi v h).x.G (r' + 1) → ℂ) (hlc : IsLocallyConstant hE) (hcs : HasCompactSupport hE)
    (hinv : ∀ y, ∀ u ∈ U, hE (y * u) = hE y) :
    L (fun y => characterAverageAdjoint μ0 ψ0 hE ((E g v h (r' + 1)).symm y)) =
      ∫ a, hE a * characterAverageSubgroup μ0 ψ0 (NormalizedLevelWhittaker g v h L μ U) a ∂(μ.map (E g v h (r' + 1)).symm) := by
  obtain ⟨hHaar, hRi⟩ := map_isHaarMeasure_and_isMulRightInvariant g v h (r' + 1) μ
  obtain ⟨hprob, hnull, -, -⟩ := id hH
  have hcpt : IsCompact (P0 : Set ((g.Qi v h).x.G (r' + 1))) := hPc.1
  set UT := U.map (E g v h (r' + 1)).toMulEquiv.toMonoidHom with hUT
  have hUTo := isOpen_map_inertEquiv g v h U hUo
  have hUTc := isCompact_map_inertEquiv g v h U hUc
  have hcsA : HasCompactSupport (characterAverageAdjoint μ0 ψ0 hE) := adj_supp hcpt hnull (fun p => (ψ0 p)⁻¹) hE hcs
  have hcsT : HasCompactSupport (fun y => characterAverageAdjoint μ0 ψ0 hE ((E g v h (r' + 1)).symm y)) :=
    hcsA.comp_homeomorph (E g v h (r' + 1)).symm.toHomeomorph
  have hinvA : ∀ y, ∀ u ∈ U, characterAverageAdjoint μ0 ψ0 hE (y * u) = characterAverageAdjoint μ0 ψ0 hE y := fun y u hu =>
    int_right_inv hnull hN hE hinv (fun p => (ψ0 p)⁻¹) y u hu
  have hinvT : ∀ y, ∀ u ∈ UT, characterAverageAdjoint μ0 ψ0 hE ((E g v h (r' + 1)).symm (y * u)) =
      characterAverageAdjoint μ0 ψ0 hE ((E g v h (r' + 1)).symm y) := by
    intro y u hu
    obtain ⟨u0, hu0, rfl⟩ := Subgroup.mem_map.1 hu
    rw [map_mul]
    have e : (E g v h (r' + 1)).symm ((E g v h (r' + 1)).toMulEquiv.toMonoidHom u0) = u0 :=
      (E g v h (r' + 1)).symm_apply_apply u0
    rw [e, hinvA _ u0 hu0]
  have hA := hAvg _ (r' + 1) (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) UT μ inferInstance hUTo hUTc L _ hcsT hinvT
  have hW : NormalizedLevelWhittaker g v h L μ U ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ :=
    ArtinGaloisProofs.SplitMirabolicAverage.const_mul_mem_whittaker (hWh UT hUTo hUTc) _
  have hWlc : IsLocallyConstant (NormalizedLevelWhittaker g v h L μ U) := ArtinGaloisProofs.SupercuspidalFixedPlace.isLocallyConstant_of_mem_whittakerModel hW
  have hadj := hAdj _ _ (r' + 1) V₀ P0 ψ0 hPc μ0 hH _ hHaar hRi hE (NormalizedLevelWhittaker g v h L μ U) hlc hcs hWlc
  rw [← hA, ← hadj, int_E g v h (r' + 1) μ]
  congr 1; funext a
  rw [(E g v h (r' + 1)).symm_apply_apply]
  simp only [NormalizedLevelWhittaker, Complex.ofReal_inv]
  rw [div_eq_mul_inv]; ring
end ArtinGaloisProofs.InertKernelAdjoint
