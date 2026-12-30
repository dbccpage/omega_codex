import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OrthogonalCycles.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.SimpleZeros.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.SimpleZeros.LimitsOfZeros
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FixedVectorRelations.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.ClassOrthogonality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.Isotropy.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientModule.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.ZeroDeterminedByForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.ZeroCount.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.Vanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.UniqueClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.Openness

namespace AbsoluteGrothendieck.UnramifiedTowerOpen
variable (p : ℕ) [Fact p.Prime]

theorem orthogonal_annihilator_cycles_holds : Alg_Cut := OrthogonalCycles.orthogonal_annihilator_cycles
theorem uniqueZeroNearSimpleZero_holds : UniqueZeroNearSimpleZero := SimpleZeroDifferenceQuotients.unique_zero_near_simple_zero
theorem kernel_of_horizontal_map_holds : Ker_Cut p := FixedVectorRelations.kernel_of_horizontal_map p
theorem unramified_tower_orthogonality_holds : Orth_Cut p := ClassOrthogonality.classOrthogonality_holds p
theorem unramifiedTowerOpen_Iso : Iso_Cut p := CrossedHomIsotropy.unramifiedTower_isotropy_holds p
theorem free_quotient_map_horizontal_holds : Quo_Cut p := FreeQuotientModule.free_quotient_map_horizontal p
theorem forms_monotonicity_holds : Mono_Cut p := TowerFormStabilizer.form_stabilizer_monotonicity p
theorem form_stabilizer_level_holds : Lvl_Cut p := TowerFormStabilizer.form_stabilizer_level p
theorem lattice_of_forms_holds : Lat_Cut p := CommonKernelFormLattice.lattice_of_forms_killing_kernel p
theorem form_separation_holds : Sep_Cut p := ZeroDeterminedByForm.zero_determined_by_form p
theorem number_of_zeros_holds : Cnt_Cut p := FormZeroCount.number_of_zeros p
theorem zeros_of_point_holds : Zer_Cut p := FormZeroCount.zeros_of_point p
theorem all_classes_of_zeros_holds : All_Cut p := FormZeroCount.all_classes_are_zeros p (form_separation_holds p)
theorem unramified_tower_limit_holds : Lim_Cut p := SimpleZeroDifferenceQuotients.limitsOfZeros_holds p
theorem openCurveQuotient_holds : PuncturedTowerCurve p := OpenCurveQuotient.unramifiedTower_quotient_of_open_curve p
theorem unramified_tower_vanishing_holds : Van_Cut p := TowerNonFreeness.vanishing_of_kernel_orthogonality orthogonal_annihilator_cycles_holds (kernel_of_horizontal_map_holds p) (unramified_tower_orthogonality_holds p) (unramifiedTowerOpen_Iso p) (free_quotient_map_horizontal_holds p)
theorem unramifiedTowerOpen_One : One_Cut p :=
  TowerNonFreeness.uniqueClass_of_steps (forms_monotonicity_holds p) (form_separation_holds p) (zeros_of_point_holds p) (all_classes_of_zeros_holds p) (unramified_tower_limit_holds p) uniqueZeroNearSimpleZero_holds
theorem not_all_free_core_holds : Core_Cut p :=
  TowerNonFreeness.nonFreeness_contradiction_of_steps (forms_monotonicity_holds p) (form_stabilizer_level_holds p) (lattice_of_forms_holds p) (zeros_of_point_holds p) (unramifiedTowerOpen_One p) (unramified_tower_vanishing_holds p)
theorem unramifiedTowerNotFree_holds : UnramifiedTowerNotFree p := TowerNonFreeness.unramifiedTowerNotFree_of_puncturedCurve (openCurveQuotient_holds p) (not_all_free_core_holds p)
theorem unramifiedTowerGroupOpen_holds : OpenGroupStatement p := TowerNonFreeness.unramifiedTowerGroupOpen_of_puncturedCurve (openCurveQuotient_holds p) (not_all_free_core_holds p)

end AbsoluteGrothendieck.UnramifiedTowerOpen
