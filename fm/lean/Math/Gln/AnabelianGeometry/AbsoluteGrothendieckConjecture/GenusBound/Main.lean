import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Hypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.SingleClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.GenusUpperBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.RatioStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.DistinctClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspCount.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.Weight
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.Transfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Pairing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.LinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.Clifford
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.HyperplaneSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.ZerosNearPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.Main

namespace AbsoluteGrothendieck.W83
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
section
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
theorem nearbyHyperplanePoints_holds : NearbyHyperplanePoints k M := GenusFunctionFields.ne_main k M
theorem hyperplanePointsSpan_holds : HyperplanePointsSpan k M := GenusFunctionFields.general_hyperplane_section_spans k M
theorem cliffordRegularForms_holds₃ : CliffordGenusBound k M := GenusFunctionFields.cliffordRegularForms_of_finiteDimensional k M
end
theorem diagonalFormKernelOrthogonal_holds : DiagonalFormKernelOrthogonal := GenusFunctionFields.lin_main
variable (p : ℕ) [Fact p.Prime]

theorem ratio_stabilizer_holds : Fix_Cut p := CuspsOfOpenSubgroups₂.ratio_stabilizer_of_hypotheses (genusBound_hypotheses p)
theorem towerRiemannHurwitz_holds : TowerRiemannHurwitz p := TowerRiemannHurwitz₂.riemannHurwitz_tower p (genusBound_hypotheses p)
theorem cuspClassesSpan_holds : CuspClassesSpanDimAndRelations p := C2.c2_main (genusBound_hypotheses p)
theorem weight_one_coordinates_holds : At_Cut p := CuspMultiplicityOne.weight_one_coordinates_of_hypotheses (genusBound_hypotheses p)
theorem existsSingleClassLevel_holds : ExistsSingleClassLevel p := CuspMultiplicityOne.existsSingleClassLevel_of_hypotheses (genusBound_hypotheses p) (three_cusps_holds p) (ratio_stabilizer_holds p)
theorem distinct_classes_holds : Dis_Cut p := CuspsOfOpenSubgroups₂.distinct_classes_of_hypotheses (genusBound_hypotheses p)
theorem first_point_classes_holds : First_Cut p := FirstPointClasses.fs_main (genusBound_hypotheses p) (three_cusps_holds p) (ratio_stabilizer_holds p) (distinct_classes_holds p) fun M => nearbyHyperplanePoints_holds _ M
theorem transfer_holds : Trf_Cut p := TransferAndWeights.genusBound_transfer_holds (genusBound_hypotheses p)
theorem weights_holds₂ : Wt_Cut p := TransferAndWeights.genusBound_weight_holds (genusBound_hypotheses p)
theorem multiplicity_one_holds : One_Cut p := CuspMultiplicityOne.cusp_class_multiplicity_one_of_hypotheses (genusBound_hypotheses p) (three_cusps_holds p) (ratio_stabilizer_holds p) (existsSingleClassLevel_holds p) (distinct_classes_holds p) (first_point_classes_holds p)
  (transfer_holds p) (weights_holds₂ p)
theorem weight_one_constant_terms_holds : W1_Cut p := Du.w1_main (genusBound_hypotheses p)
theorem kernelOrthogonalToCuspSpan_holds : KernelOrthogonalToCuspSpan p := Pr.genusBound_pairing_holds (genusBound_hypotheses p) (weight_one_constant_terms_holds p)
theorem commonCuspExponent_holds : CommonCuspExponent p := CuspMultiplicityOne.weightOneCoordinates_holds (genusBound_hypotheses p)
theorem towerGenusLe_holds : TowerGenusLe p := CuspMultiplicityOne.towerGenusLe_of_hyperplaneSpan_of_clifford (genusBound_hypotheses p) (multiplicity_one_holds p) (three_cusps_holds p) (cuspClassesSpan_holds p) (kernelOrthogonalToCuspSpan_holds p) (towerRiemannHurwitz_holds p)
  diagonalFormKernelOrthogonal_holds fun M => ⟨hyperplanePointsSpan_holds _ M, cliffordRegularForms_holds₃ _ M⟩
theorem differentialInjective_holds : DifferentialInjective p := WeightOneInjectivity₃.differentialInjective_of_span_of_clifford (genusBound_hypotheses p) (multiplicity_one_holds p) (three_cusps_holds p) (cuspClassesSpan_holds p) (kernelOrthogonalToCuspSpan_holds p) (towerRiemannHurwitz_holds p)
  diagonalFormKernelOrthogonal_holds fun M => ⟨hyperplanePointsSpan_holds _ M, cliffordRegularForms_holds₃ _ M⟩
theorem genusBound_implication : GenusBoundMainStatement p := CuspMultiplicityOne.genusBound_implication_of_towerGenusLe_of_curve (fun _ => towerGenusLe_holds p) fun _ => curveOfGenusBound_holds p
theorem localTheoremReduction_genusBound : LocalTheoremReduction p := CuspMultiplicityOne.localTheoremReduction_holds
theorem local_theorem_of_towerHasBranchPoint (h : TowerHasBranchPoint p) : L1c p := genusBound_implication p (genusBound_hypotheses p) h (CrossedProductTowers.existsFullTower₂ p)
theorem localTheoremOpenSubgroup_of_towerHasBranchPoint (h : TowerHasBranchPoint p) : LocalTheoremOpenSubgroup p := localTheoremReduction_genusBound p (W71.w71_Ex p) (local_theorem_of_towerHasBranchPoint p h)

end AbsoluteGrothendieck.W83
