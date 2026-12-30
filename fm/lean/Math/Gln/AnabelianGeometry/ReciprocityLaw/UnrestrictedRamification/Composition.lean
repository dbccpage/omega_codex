import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.StableReduction
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierCriteria
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
variable (purity_and_riemann_hypothesis : IntegralRep.Main) (galois : GaloisSteps) (steps : CurveSteps)
include purity_and_riemann_hypothesis

include galois steps in
theorem curveOfNondegenerate_of_steps (good : Step.GoodReduction)
    (finite : Prym.FiniteRamification) : CurveOfNondegenerate :=
  curveOfNondegenerate_of steps.curveOverIffModel steps.curveIffCurveOver steps.layers galois.density
    steps.localToGlobal Weights.curveOfFillings Weights.fillingsInherit finite
    (fun _ _ _ _ _ _ _ _ _ F h => h.filling F)
    (GoodPlaces.hasGoodPlaces_of purity_and_riemann_hypothesis good Degeneration.goodReductionCriterion)
    fun _ _ _ _ ℓ _ hX hW => Degeneration.hasUnitClass hX hW ℓ

theorem periodicOfDegenerate : Cuts.PeriodicOfDegenerate :=
  Cuts.periodicOfDegenerate_of purity_and_riemann_hypothesis Degeneration.toricRankDrops fun _ _ _ _ =>
    Degeneration.graphCharacters (Cuts.localDichotomy_of Cuts.cuspsCyclotomic)

variable (curve : CurveOfNondegenerate)
include steps curve

theorem smoothOrNodal_of_steps : SmoothOrNodal :=
  smoothOrNodal_of steps.curveOverIffModel curve steps.curveIffCurveOver
    (Cuts.nodalOfDegenerate (periodicOfDegenerate purity_and_riemann_hypothesis) balancedOfWeightOne)
    (Cuts.finiteOrbits steps.weightsOfCurve steps.compatibleOfCurve) weightsOfWeightOne

include galois

theorem lawWithoutRamification_of_steps : LawWithoutRamification :=
  lawWithoutRamification_of (reciprocityLaw_of galois steps) steps.curveOverIffModel curve
    weightsOfCurvePlaces (Cuts.nondegenerateOfCurvePlace (periodicOfDegenerate purity_and_riemann_hypothesis))
    (Cuts.nondegenerateOfCoinvariants (periodicOfDegenerate purity_and_riemann_hypothesis))

theorem onePlaceCriterion_of_steps (notNodal : Cuts.NodalIsNotCurveAt)
    (kept : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsCurve →
      ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal) : OnePlaceCriterion :=
  onePlaceCriterion_of (reciprocityLaw_of galois steps) steps.curveOverIffModel curve
    steps.curveIffCurveOver typeOfModel weightsOfCurvePlaces
    (Cuts.nodalOfDegenerate (periodicOfDegenerate purity_and_riemann_hypothesis) balancedOfWeightOne) notNodal kept
    weightsOfOnePlace

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
