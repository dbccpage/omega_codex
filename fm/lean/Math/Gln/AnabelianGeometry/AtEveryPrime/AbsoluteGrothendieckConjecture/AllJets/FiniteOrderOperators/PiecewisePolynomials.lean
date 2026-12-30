import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.PiecewisePolynomials
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}

theorem isOpen_level_subgroup_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hVo : IsOpen (V : Set F)) (k : ℕ) : IsOpen (st_M p V k : Set F) := by
  obtain ⟨hPV, RV, bV, μV, hbV, hμV⟩ := hC.2.2 V hVo
  exact Subgroup.isOpen_mono (FirstOrderJetsCompleteCurves.InductionSteps.st_M_ge p V k)
    (SenOperatorOnFunctions.FunctionNormBounds.nrm_N_open p (SenOperatorOnFunctions.MagnusCoordinates.magnusExpansion_holds₂ p) V hVo hPV hbV hμV k)

end

end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
