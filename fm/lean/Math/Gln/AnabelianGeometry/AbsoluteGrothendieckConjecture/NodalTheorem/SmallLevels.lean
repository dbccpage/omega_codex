import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.CofinalLevels.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
variable (p : ℕ) [Fact p.Prime]
theorem levelChainCofinal_holds₅ : CofinalityStatement p := CofinalLevels.levelChainCofinal_holds₄ p
theorem existsCompleteCurveInstance_holds₄ : ExistsCompleteCurveInstance p := CofinalLevels.existsCompleteCurveInstance_of_levelChainCofinal p (CurveGroupType.existsGraphMovingExtension_holds p) (levelChainCofinal_holds₅ p)
end AbsoluteGrothendieck.ProfiniteNodalTheorem
