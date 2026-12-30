import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.LiftingFromAveraging
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.Averaging
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting

variable (p : ℕ) [Fact p.Prime]

theorem averagingOverCoprimeIndex_holds : AveragingOverCoprimeIndex := by
  intro G P' P _ _ _ _ q hq hab G₁ _ hcop φ φ₁ h₁ N hNn hN
  exact exists_lift_of_lift_on_coprime_index q hq hab G₁ hcop φ φ₁ h₁ N hNn hN

theorem pGroupKernelLifting_holds : PGroupKernelLifting p :=
  pGroupKernelLifting_of_averaging p averagingOverCoprimeIndex_holds

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
