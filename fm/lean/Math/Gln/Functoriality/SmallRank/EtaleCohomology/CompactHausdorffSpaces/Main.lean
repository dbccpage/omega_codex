import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.LocalVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.FibreAcyclic
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.ClosedPointVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.CartesianArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.RestrictionOfClasses
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.RankOneProjections
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AffineLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.IntegralComparison
namespace UniformisedCohomology
namespace TopMain
variable (Λ : Type) [CommRing Λ]
theorem calcCP : VanishingOfZeroAtClosedPoints Λ := stCP Λ
theorem comparison_at_points_holds : ClosedPointIsoCriterion Λ := closedPointIsoCriterion_holds Λ
theorem pushforwardStalkAcyclic_holds : PushforwardStalkAcyclic Λ := pushforwardStalkAcyclic_of_closedPoint (Λ := Λ) (stCP Λ)
theorem topologicalProperBaseChange_holds : TopologicalProperBaseChange Λ := topologicalProperBaseChange_of_closedPoint (Λ := Λ) (stCP Λ) (closedPointIsoCriterion_holds Λ)
theorem tautness_holds : CohomologyTautness Λ := cohomologyTautness_of_stalkAcyclic (Λ := Λ) (pushforwardStalkAcyclic_holds Λ)
theorem mayer_vietoris_holds : ClosedMayerVietoris Λ := closedMayerVietoris_of_closedPointIsoCriterion (Λ := Λ) (closedPointIsoCriterion_holds Λ)
theorem continuity_holds : InverseLimitContinuity Λ := inverseLimitContinuity_holds Λ
theorem calcH0 : ConstantCoeffHZero Λ := constantCoeffHZero_holds (Λ := Λ)
theorem calcH1 : ConstantCoeffHOne Λ := constantCoeffHOne_holds (Λ := Λ)
theorem cohomological_dim_zero_holds : CohDimTotallyDisconnected Λ := cohDimTotallyDisconnected_of_tautness Λ (tautness_holds Λ) (mayer_vietoris_holds Λ)
theorem cohDimEuclideanSubspace_holds : CohDimEuclideanSubspace Λ := cohDimEuclideanSubspace_of_tautness Λ (tautness_holds Λ) (mayer_vietoris_holds Λ)
theorem cohDimFibration_holds : CohDimFibreBound Λ := cohDimFibration_of_stalkAcyclic Λ (pushforwardStalkAcyclic_holds Λ) (closedPointIsoCriterion_holds Λ)
theorem calcRel : StRel Λ := stRel (closedPointIsoCriterion_holds Λ) (pushforwardStalkAcyclic_holds Λ)
theorem calcC0 : ComparisonIntegralOverComplex Λ := comparisonIntegralOverComplex_holds Λ
theorem calcEx : StEx Λ := stEx stInt projectiveSpaceAnalytification_holds (cohomological_dim_zero_holds Λ) (cohDimEuclideanSubspace_holds Λ) (cohDimFibration_holds Λ)
theorem calcAll {n : ℕ} [EtaleCohomologyTheory.Tor Λ n] (hCP1 : ComparisonProjectiveLine Λ n) : StCAll Λ n :=
  stCAll stFun stInt projectiveSpaceAnalytification_holds (calcRel Λ) (calcC0 Λ) hCP1
end TopMain
end UniformisedCohomology
