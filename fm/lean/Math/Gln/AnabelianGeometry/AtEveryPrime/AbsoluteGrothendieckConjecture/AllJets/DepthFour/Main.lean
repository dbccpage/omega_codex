import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorTraceBound (dif)
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas HasBilinearPart om)
open AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
  {g : ℕ} {α β : Fin g → V}
  {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} {κ : Fin R → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
  {n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → ℂ_[p])}
variable (cx : nilpotentPartDerivationHypotheses ρ T l y V g α β)
include cx

omit cx in
theorem depthFour_of_nilpotentPartIsDerivation_atEveryPrime (p : ℕ) [Fact p.Prime] (hS : SemisimplePartExists) (hT : SenOperatorWeightFactsAtEveryPrime p) (hG : GenericOrGeneratorStatementAtEveryPrime p) (hR : LeadingFormRealizationAtEveryPrime p)
    (hD : DerivationStepAtEveryPrime p) : DepthFourInnerAtEveryPrime p := by
  intro B c T st l hl V hV h2 h4
  obtain ⟨g, α, β, gen, -⟩ := (hG B c V hV.1).1
  obtain ⟨y, -, y31, y2, yk, yq⟩ := Og.exists_weightZeroForm_depthFour (hT B c T st V hV.1) (hS _ _ T) hV.1 (hl V hV.1) h2 h4
  exact ⟨y, of_all ⟨hV.1, hT B c T st V hV.1, basicProperties_derivative_of_prime_atEveryPrime p B c T st.2 V hV.1, gen, hS _ _ T,
    fun j f h1 h2 => (hD B c T st V hV.1 j f h1 h2).2.2, hR B c V hV.1 g α β gen, hl V hV.1, y31, y2, yk 2, yq⟩⟩

end

end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
