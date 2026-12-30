import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.UnramifiedReducible
import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ConstantOnRamifiedPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
open NumberField MeasureTheory Complex
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy
namespace ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces

theorem nonempty_of_prob {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := measure_univ (μ := μ)
  rw [Measure.eq_zero_of_isEmpty μ] at h1
  simp at h1

theorem contAt_const {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℂ → ℂ)
    (G : ℂ → ℂ) (hG : Differentiable ℂ G) (hF : ∀ o s, F o s = G s) (M : ℝ) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit.ContAt (fun s => ∫ o, F o s ∂μ) M (G M) := by
  refine ⟨Set.univ, G, isOpen_univ, isPreconnected_univ, Set.mem_univ _, hG.differentiableOn, rfl, 0,
    fun s _ => ⟨trivial, ?_⟩⟩
  simp [hF]

theorem mono_diff {x : LocalCorrespondence.LF} (c : ℂ) (j : ℤ) : Differentiable ℂ fun s : ℂ => c * ((x.q : ℂ) ^ (-(1 / 2 + s))) ^ j := by
  have hq : (x.q : ℂ) ≠ 0 := ArtinGaloisProofs.UnramifiedTwistGammaFactor.q_ne' x
  intro s
  refine DifferentiableAt.const_mul ?_ c
  refine DifferentiableAt.zpow ?_ (Or.inl ?_)
  · exact ((differentiableAt_id.const_add (1 / 2 : ℂ)).neg).const_cpow (Or.inl hq)
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl hq)

end ArtinGaloisProofs.GammaEpsilonAtRamifiedPlaces
