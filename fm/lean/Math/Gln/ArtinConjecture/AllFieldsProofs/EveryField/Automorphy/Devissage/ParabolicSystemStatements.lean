import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx

def FlagTransitivity : Prop := ∀ (K : Type) [Field K] (N : ℕ) (σ : Finset ℕ), σ ⊆ Finset.Ioo 0 N →
  ∀ F : ℕ → CoordSubspace K N, (∀ j ∈ σ, Module.finrank K (F j) = j) → (∀ i ∈ σ, ∀ j ∈ σ, i ≤ j → F i ≤ F j) →
  ∃ g : GeneralLinearOver K N, ∀ j ∈ σ, (F j).map (Matrix.toLin' (g : Matrix (Fin N) (Fin N) K)) = stdSub K N j

def YZeroResOfFlagTransitivity : Prop := FlagTransitivity → YZeroRes

def YZeroResOfFlagAndReduction : Prop := FlagTransitivity → YZeroResOfFlagTransitivity → YZeroRes

theorem yZeroResOfFlagAndReduction_holds : YZeroResOfFlagAndReduction := fun f r => r f

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
