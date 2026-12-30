import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.CohomologicalRetract
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto.AverageP

theorem triv_chi {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢) (k : K) : (((ArithmeticGroupCohomology.Level.triv ℂ K).χ k : ℂˣ) : ℂ) = 1 := rfl

theorem avgKill_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂.AvgKill := by
  intro T 𝒢 Γ _ _ _ _ M _ _ K₁ K₂ le fin a₁ a₂ compat ρ ι n t h x
  have : Finite ((ArithmeticGroupCohomology.Level.triv ℂ K₁).K ⧸ (ArithmeticGroupCohomology.Level.triv ℂ K₂).K.subgroupOf (ArithmeticGroupCohomology.Level.triv ℂ K₁).K) := fin
  exact kill_of_le (L1 := ArithmeticGroupCohomology.Level.triv ℂ K₁) (L2 := ArithmeticGroupCohomology.Level.triv ℂ K₂) le (triv_chi K₁) (triv_chi K₂) a₁ a₂
    compat ρ ι n t h x

theorem averageHeckeCompatibility_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂.AverageHeckeCompatibility := by
  intro E _ N Sj K₁ K₂ le a₁ a₂ h₁ h₂ M _ _ t
  exact transl_op_eq_of_spherical (fun f hf => sub_mono le (triv_chi K₁) (triv_chi K₂) hf) a₁ a₂ h₁ h₂ t

end ArtinAllFieldsProofs.EfAuto.AverageP
