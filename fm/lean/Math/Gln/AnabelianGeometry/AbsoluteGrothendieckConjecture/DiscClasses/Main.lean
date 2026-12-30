import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.LocalizedLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Restrictions.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Restrictions.Tangency
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.UnionsOfDiscs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.Cone
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.LeafBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.FiniteOrderPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.Multiplication
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.ClassParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.LaurentCorrespondences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.RestrictionDivisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafTransport.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafIsomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.PartDimensions.DimensionEquality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafData.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Classes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.FieldExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Deformation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Plane

namespace AbsoluteGrothendieck.DiscClassDeformation
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem discClass_component_uniqueness : Uniq_Cut p := ComponentNorms.component_uniqueness_on_representatives p
theorem discClass_component_norms : Norm_Cut p := ComponentNorms.component_norm_properties p (discClass_component_uniqueness p)
theorem discClass_finite_order_translations : Tau_Cut p := FiniteOrderTranslations.finite_order_translation_properties p (discClass_component_uniqueness p)
theorem discClass_restrictions : PolydiscRestrictionProperties p := NearComponentRestrictions.restriction_translation_and_continuity p (discClass_component_uniqueness p)
theorem w93_Run : Run_Cut p := ApproximateIndicators.discIndicatorApproximation_holds p
theorem discClass_laurent_correspondences : Alg_Cut := BoundedPoles.laurent_correspondences_keep_orders
theorem discClass_cone : Cone_Cut p := ApproximateIndicators.coneOfIndicatorApprox_holds p (w93_Run p)
theorem discClass_base : Base_Cut p := HasHorizontalCoordinates.leafBasicFactsOfNorm_holds p (discClass_component_norms p)
theorem discClass_growth_vector_multiplication : Mul_Cut p := GrowthVectors.growth_vector_multiplication_properties p (discClass_base p) (w93_Run p)
theorem discClass_class_parts : Th_Cut p := GrowthVectors.growth_class_part_properties p (discClass_base p) (w93_Run p) (discClass_growth_vector_multiplication p)
theorem discClass_bounded_poles : Pole_Cut p := BoundedPoles.connection_polynomial_limits_bounded_poles p (discClass_component_norms p) (discClass_base p) (w93_Run p) discClass_laurent_correspondences
theorem discClass_splitting : Spl_Cut p := ApproximateIndicators.splittingOfParts_holds p (discClass_base p) (w93_Run p) (discClass_bounded_poles p)
theorem discClass_restriction_divisibility : Res_Cut p := RestrictionDivisibility.restriction_divisibility_properties p (discClass_component_norms p) (discClass_base p) (discClass_growth_vector_multiplication p)
theorem w93_Tr : Tr_Cut p := Tr.leafTransportOfParts_holds p (discClass_base p) (discClass_class_parts p)
theorem discClass_leaf_isomorphisms : Iso_Cut p := LeafIsomorphisms.leaf_isomorphism_properties p (discClass_base p) (discClass_growth_vector_multiplication p)
theorem discClass_component_comparison : J_Cut p := ComponentComparison.componentComparison_holds p (discClass_component_uniqueness p) (discClass_component_norms p) (discClass_base p)
theorem w93_Dle : Dle_Cut p :=
  PartDimensions.dl9_deformationInequalityOfParts p (discClass_component_uniqueness p) (discClass_base p) (w93_Run p) (discClass_growth_vector_multiplication p) (discClass_class_parts p) (discClass_cone p) (discClass_component_comparison p)
theorem discClass_tangent : Tan_Cut p := NearComponentRestrictions.on_Tan p
theorem discClass_relation_vectors : St_Cut p := ExistsDiscData.relation_vector_properties p (discClass_component_uniqueness p) (discClass_restrictions p)
theorem discClass_leaf_data : NearLinesDataNear p := ExistsDiscData.leaf_data_properties p (discClass_component_uniqueness p) (discClass_restrictions p)
theorem discClass_chart : Chart_Cut p := HasHorizontalCoordinates.horizontalChartOfParts_holds p (discClass_component_uniqueness p) (discClass_finite_order_translations p) (discClass_restrictions p) (discClass_base p)

theorem classesOnLine_holds : ClassesStatement p :=
  Top.discClassesOfParts_holds p (discClass_base p) (discClass_relation_vectors p) (discClass_chart p) (discClass_splitting p) (discClass_class_parts p) (discClass_restriction_divisibility p) (discClass_leaf_isomorphisms p)
theorem eigenbasisBaseChange_holds₂ : BaseChangeStatement p := Top.baseChangeOfParts_holds p (discClass_relation_vectors p) (discClass_chart p) (discClass_splitting p) (discClass_class_parts p) (w93_Tr p) (classesOnLine_holds p)
theorem thickLeafBaseExtensionLemma_holds : ThickLeafAuxiliaryLemma p :=
  Top.planeAssembly_holds p (discClass_base p) (discClass_relation_vectors p) (discClass_chart p) (discClass_splitting p) (discClass_class_parts p) (w93_Tr p) (discClass_leaf_isomorphisms p) (classesOnLine_holds p)
theorem discClass_theorem_of_thickLeafTheorem : ThickLeafTheorem p → ThickLeafPointLemma p :=
  Top.discDeformationStatementOfParts_holds p (discClass_tangent p) (discClass_relation_vectors p) (discClass_chart p) (discClass_splitting p) (discClass_class_parts p) (discClass_leaf_data p) (w93_Dle p) (classesOnLine_holds p)

end AbsoluteGrothendieck.DiscClassDeformation
