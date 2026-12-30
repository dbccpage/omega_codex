import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixCongruence

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup
variable (p : ℕ) [Fact p.Prime]

theorem coordinatesExist_holds₃ : MatrixStep p := by
  intro H0 F _ _ _ _ _ _ ρ hA V h act ab hP
  exact ⟨fun σ hσ v hv => binomialMonomial_action_eq_openActionSubst hP σ hσ hv, fun σ hσ τ hτ f => openActionSubst_mul_apply hP hσ hτ f,
    fun n => exists_open_openActionMatrixEntry_congr hA hP n⟩

end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
