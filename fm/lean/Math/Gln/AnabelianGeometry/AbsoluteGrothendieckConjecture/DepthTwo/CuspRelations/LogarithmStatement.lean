import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleEquivariance

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def logOneAddXSubst : Prop :=
  ∀ {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (m : Fin h),
    subst (fun k => MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubstSeries p a σ k)) (logOneAddXPadicComplex p m) =
      ∑ j, C ((rankOneBaseCp p).ι (a σ m j)) * logOneAddXPadicComplex p j

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
