import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.InnerKernel.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.Coproduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.LiftingSolutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.Minors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Unipotence.Main

namespace ProPGrothendieck.SO.A
theorem unipotent_padic_powers : ProPGrothendieck.SO.A.U.PadicPowersOfAutomorphisms := ProPGrothendieck.SO.A.U.padic_power_statement_holds
theorem unipotent_inner_layer_finite_order : ProPGrothendieck.SO.A.U.InnerLayerFiniteOrderMultiplier := ProPGrothendieck.SO.A.U.inner_layer_finite_order_of affine_first_preliminary unipotentSubgroupWeights_holds fixedPoints_statements_hold.1 unipotent_padic_powers z_AE
theorem unipotent_first_auxiliary : ProPGrothendieck.SO.A.U.HighCochainsStayHigh := ProPGrothendieck.SO.A.U.highCochainsStayHigh_holds
theorem unipotent_pair_defect_nilpotent : ProPGrothendieck.SO.A.U.PairDefectNilpotent := ProPGrothendieck.SO.A.U.cusp_statement_holds
theorem z_U_FS : ProPGrothendieck.SO.A.U.StablePieceAtOne := ProPGrothendieck.SO.A.U.fs_of unipotent_first_auxiliary unipotent_pair_defect_nilpotent
theorem unipotent_second_auxiliary : ProPGrothendieck.SO.A.U.MM := ProPGrothendieck.SO.A.U.main_statement_holds
theorem unipotent_double_weight_good_point : ProPGrothendieck.SO.A.U.DoubleWeightGoodPoint := (ProPGrothendieck.SO.A.U.double_weight_good_point_of · · · fun _ _ _ _ _ _ _ _ _ _ => ProPGrothendieck.SO.A.U.Sf_of_Pn) restrictedRamification_holds boundedDegreeOfFiniteRank_holds unipotent_second_auxiliary
theorem unipotent_third_auxiliary : ProPGrothendieck.SO.A.U.GaugeMinorsStatement := ProPGrothendieck.SO.A.U.gaugeMinors_of_hypothesis locally_finite_line_connections
theorem unipotent_roots_are_homomorphisms : ProPGrothendieck.SO.A.U.RootsAreHomomorphisms := ProPGrothendieck.SO.A.U.auxiliary_statement_of_inputs (F.t0_of (VirtuallySolubleAction.derivedLengthBounded_of_nodalCurveReduction VirtuallySolubleAction.nodalCurveReduction_holds₇)) affine_unipotent_roots
theorem z_U_RW : ProPGrothendieck.SO.A.U.RootWeightsAmongGenerators := ProPGrothendieck.SO.A.U.rw_of unipotent_roots_are_homomorphisms
theorem law_head : A.L0 ∧ A.L1 ∧ M0M ∧ GeometricOrbitComplexMembers := U.law_of rootsMapOntoRoots_holds nondegeneracy_holds longest_words_restrict_to_layer unipotent_inner_layer_finite_order z_U_FS unipotent_double_weight_good_point unipotent_third_auxiliary z_U_RW bounded_coefficients_any_words
end ProPGrothendieck.SO.A
