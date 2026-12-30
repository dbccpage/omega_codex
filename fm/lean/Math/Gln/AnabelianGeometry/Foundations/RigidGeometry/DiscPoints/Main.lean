import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.DivisorOfFunction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.FinitePolarPart
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.Lemmas
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.PlaceOverCentre
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.RegularOffCentres
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.ValueTransport
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.FromPolarFunctions
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem function_of_positive_relation_holds (hN : N1) (hX1 : X1) (hM2 : M2) : FunctionOfPositiveRelation :=
  function_of_positive_relation_of (finite_polar_part_regular_of hN (polar_functions_regular_holds hM2)) (series_order_bound_regular_of hN disc_parameter_division_holds (disc_points_distinct_holds hM2) (unique_place_over_centre_holds hX1)) divisor_eq_of_degree_zero_holds

theorem function_of_positive_relation_mu_holds (hN : N1) (hX1 : X1) (hM2 : M2) : FunctionOfPositiveRelationMu := function_of_positive_relation_mu_of (function_of_positive_relation_holds hN hX1 hM2)

theorem disc_points_class_map_holds (hW1 : W1) (hN : N1) (hX1 : X1) (hM2 : M2) : DiscPointsClassMap :=
  disc_points_class_map_of_positive_relation hW1 hN hX1 (function_of_positive_relation_holds hN hX1 hM2)

theorem local_series_lemma_mu_holds : LocalSeriesLemmaMu := local_series_lemma_mu_of (local_series_lemma_of exists_disc_series_map_holds (disc_uniformiser_of disc_parameter_division_holds) (order_of_series_dvd_of disc_parameter_division_holds))
end PadicSections.G.LocalCurveModels
