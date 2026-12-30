import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ActionDifferentialStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ActionCommutesWithDifferentialAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z), ∀ u ∈ s.act.G, ∀ r : Fin M.R,
    ∑ i, s.U u i r * (th p (s.δ i) - 1) = openActionSubst p s.act u (th p (s.δ r) - 1)

end

end AbsoluteGrothendieck.ConstantClassPlane
