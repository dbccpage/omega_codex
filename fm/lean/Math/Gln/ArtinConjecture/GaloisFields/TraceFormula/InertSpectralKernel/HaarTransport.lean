import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertSpectralKernel.EquivariantUniqueness
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalMultiplicityOne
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

theorem update_eq_inertEquiv (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (n : ℕ) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)
    (a : (g.Qi v h).x.G n) : Function.update y ⟨_, inert_place_mem_placesAbove g v h⟩ a = E g v h n a := by
  funext i
  obtain rfl := idx_eq g v h i
  simp [E_apply, inertPlacePoint]

theorem E_symm_apply (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (n : ℕ)
    (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n) : (E g v h n).symm y = y ⟨_, inert_place_mem_placesAbove g v h⟩ := rfl

theorem update_mul_eq_mul_inertEmbed (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (n : ℕ) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)
    (κ : (g.Qi v h).x.G n) :
    Function.update y ⟨_, inert_place_mem_placesAbove g v h⟩ (y ⟨_, inert_place_mem_placesAbove g v h⟩ * κ) = y * inertPlacePoint g v h κ := by
  rw [update_eq_inertEquiv, map_mul, show E g v h n (y ⟨_, inert_place_mem_placesAbove g v h⟩) = y from (E g v h n).apply_symm_apply y, E_apply]

instance bG (x : LocalCorrespondence.LF) (n : ℕ) : BorelSpace (x.G n) := ⟨rfl⟩

theorem int_E (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (n : ℕ)
    (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)) (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n → ℂ) :
    ∫ y, f y ∂μ = ∫ a, f (E g v h n a) ∂(μ.map (E g v h n).symm) := by
  have := integral_map_equiv (μ := μ) ((E g v h n).symm.toHomeomorph.toMeasurableEquiv) (fun a => f (E g v h n a))
  simp only [Homeomorph.toMeasurableEquiv_coe] at this
  calc ∫ y, f y ∂μ = ∫ y, f (E g v h n ((E g v h n).symm.toHomeomorph y)) ∂μ := by
        congr 1; funext y; exact congrArg f ((E g v h n).apply_symm_apply y).symm
    _ = _ := this.symm

theorem map_isHaarMeasure_and_isMulRightInvariant (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (n : ℕ)
    (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) n)) [μ.IsHaarMeasure] :
    (μ.map (E g v h n).symm).IsHaarMeasure ∧ (μ.map (E g v h n).symm).IsMulRightInvariant := by
  have h1 : (μ.map (E g v h n).symm).IsHaarMeasure := (E g v h n).symm.isHaarMeasure_map μ
  exact ⟨h1, SymplecticTransfer.haar_right_GL (F := k) (v := (g.Qi v h).w) _⟩

end ArtinGaloisProofs.InertKernelAdjoint
