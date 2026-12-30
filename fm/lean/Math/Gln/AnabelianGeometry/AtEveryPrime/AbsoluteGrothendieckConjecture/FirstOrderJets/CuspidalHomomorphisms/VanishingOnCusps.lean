import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.VanishingOnCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : BaseAtEveryPrime p} (c : CapAtEveryPrime p B)

theorem exists_character_descent_projToImage (V : Subgroup c.F) (ψ : V →* ℂ_[p]ˣ) (h0 : ∀ r : V, (r : c.F) ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x → ψ r = 1) :
    ∃ χ : V.map c.pr →* ℂ_[p]ˣ, ∀ v, χ (projToImage c V v) = ψ v := by
  let q : V →* V.map c.pr := c.pr.subgroupMap V
  refine ⟨q.liftOfSurjective (projToImage_surjective c V) ⟨ψ, fun r hr => h0 r ((c.pr_ker _).1 (congrArg Subtype.val hr))⟩,
    fun v => ?_⟩
  exact q.liftOfRightInverse_comp_apply _ _ _ v

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime
