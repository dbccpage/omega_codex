import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InductiveStep.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.InductionStep.TopDegree
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem restrict_mem_bidegreeSpan (V N : Subgroup F) (hNV : N ≤ V) (D : Set (ℕ × ℕ))
    (hres : ∀ d, ∀ h ∈ Mon p ρ V d, (fun v : N => h ⟨v, hNV v.2⟩) ∈ Mon p ρ N d) :
    ∀ g ∈ BidegreeSpan p ρ V D, step_res p V N hNV g ∈ BidegreeSpan p ρ N D := by
  intro g hg
  have hle : BidegreeSpan p ρ V D ≤ (BidegreeSpan p ρ N D).comap (step_res p V N hNV) := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨d, hd, hg⟩
    exact step_mon_mem p ρ N hd (hres d g hg)
  exact hle hg

theorem polyDifference_mono (V : Subgroup F) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') :
    CuspQuotientBidegreeFunctionals p ρ V D ⊆ CuspQuotientBidegreeFunctionals p ρ V D' :=
  fun _ hf => ⟨hf.1, hf.2.1, fun y => bidegreeSpan_le_of_subset p ρ V h (hf.2.2 y)⟩

end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
