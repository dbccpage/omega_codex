import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.CurveWeights
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.FrobeniusWeight
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HeckeWeilWeight
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveDeterminants
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveHodgeTate
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierLocalCurves
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.WeightOne

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Filter

variable (K : Type) [Field K] [NumberField K] (X : Extension K)

theorem weightsOfCurvePlaces (hX : X.IsHyperbolic) (h : ∀ᶠ v in cofinite, v ∈ X.curvePlaces) :
    X.IsHodgeTate ∧ ∀ᶠ v in cofinite, X.WeightsAt v := by
  refine ⟨isHodgeTate_of_curvePlaces_of conversion hodgeTateOfCurve hX h, ?_⟩
  filter_upwards [h, eventually_prime_under (K := K) (eventually_cofinite_ne 2)] with v h odd
  obtain ⟨p, hp, -, hv, -⟩ := Weights.localBasics.embedding K v
  exact (weightsOfLocalCurve hodgeTateOfCurve K X hX p (odd p hp.out hv) v h hv).1

theorem weightsOfWeightOne (p : ℕ) [Fact p.Prime] : X.IsHyperbolic → X.IsHodgeTate → p ≠ 2 →
    X.HodgeTateAt p → X.HasWeightOneAt p → ∀ᶠ v in cofinite, X.WeightsAt v :=
  eventually_weightsAt_of_weightOne_of conversion determinantWeight heckeWeights balancedOfWeightOne
    weilWeightOfWeights

theorem weightsOfOnePlace (v : Place K) (hX : ∃ g n, 2 < 2 * g + n ∧ X.HasType g n)
    (hT : X.IsHodgeTate) (h : X.HasModelNear v) :
    X.IsHyperbolic ∧ ∀ᶠ v in cofinite, X.WeightsAt v := by
  obtain ⟨k, _, _, _, _, _, ⟨M⟩⟩ := h
  exact eventually_weightsAt_of_model_of conversion determinantWeight heckeWeights
    balancedOfWeightOne curveDeterminants v hX hT M

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
