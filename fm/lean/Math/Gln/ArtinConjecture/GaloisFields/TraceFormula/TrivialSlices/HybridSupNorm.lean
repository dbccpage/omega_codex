import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.MinorBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Ns
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem mix_sup (hC : ConjStd) (S : Sys T Tw n gc g κ O) (hX : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystem S) (i i' : ArtinGalois.PW.Fam Tw)
    (μ μ' : (places k).P →₀ ℕ) (hμ : IsSupportedOffS T Tw n gc μ) (hμ' : IsSupportedOffS T Tw n gc μ') (P : Finset (places k).V) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s, g.InAdelicSymmetricSpace s → ‖(FiniteLocalData.mix P (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ)).Φ s‖ ≤ B := by
  have hEO := exceptionalSet_admissible g S hX
  have hD := dsW_std g S hX i μ hμ
  have hD' := dsW_std g S hX i' μ' hμ'
  have hBD : ∀ v, ∃ B : ℝ, ∀ s, g.InAdelicSymmetricSpace s → ‖fac g (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) v s‖ ≤ B := hD.choose_spec.2.2.2.1
  have hBD' : ∀ v, ∃ B : ℝ, ∀ s, g.InAdelicSymmetricSpace s → ‖fac g (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i' μ') v s‖ ≤ B := hD'.choose_spec.2.2.2.1
  let Bf : (places k).V → ℝ := fun v => max 1 (max (hBD v).choose (hBD' v).choose)
  let Fx : Finset (places k).V := ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S ∪ P ∪ μ.support.image pl ∪ μ'.support.image pl
  have hone : ∀ v, 1 ≤ Bf v := fun v => le_max_left _ _
  refine ⟨∏ v ∈ Fx, Bf v, ?_, fun s hs => ?_⟩
  · calc (1 : ℝ) = ∏ v ∈ Fx, (1 : ℝ) := by simp
      _ ≤ ∏ v ∈ Fx, Bf v := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun v _ => hone v)
  rw [mix_Φ_fac]
  refine finprod_norm_le _ Fx Bf hone (fun v hv => ?_) (fun v _ => ?_)
  · have hvE : v ∉ ArtinGalois.AutomorphicHeckeAnalysis.L10.E0 S := fun h => hv (by simp [Fx, h])
    have hvP : v ∉ P := fun h => hv (by simp [Fx, h])
    have hμv : ∀ p ∈ μ.support, pl p ≠ v := fun p hp e => hv (by
      simp only [Fx, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨p, hp, e⟩))
    have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hEO.1 v h)
    have hT := hEO.2.2.2.2.1 v (Or.inl hvE)
    rw [if_neg hvP]
    exact fac_le_one g hC S _ _ hEO.2.1 v hT.1 hT.2 i μ _ hD hvS hvE hμv s hs
  · split_ifs
    · exact le_trans ((hBD' v).choose_spec s hs) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans ((hBD v).choose_spec s hs) (le_trans (le_max_left _ _) (le_max_right _ _))
end Ns
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
