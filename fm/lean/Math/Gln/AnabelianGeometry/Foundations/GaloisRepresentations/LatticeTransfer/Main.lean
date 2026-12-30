import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.FromCount
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.PullbackInSpan
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.PointMembership
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.LatticeIndependence
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
theorem latticeTransferStatement_holds (hCT : DimensionCount₃) (hC2 : C2) (hC3 : C3) (hD2 : D2) (hBd : Bd) (hG4 : G4) (hU4 : U4) (hK1 : K1)
    (hFu : SizeBounds₂) (hSp : DoubleDifferenceSpanStatement) (hLg : TransferLiftPeriodsVanish) (hLf : StableLiftStatement) (hDa : EquivariantMapCountData) : LatticeTransferStatement :=
  latticeTransfer_of_dimensionCount hCT hDa torsionBasisMatrixStatement_holds (liftExistence_of_latticeTransferPointsMem (latticeTransferPointsMem_of_Sp hSp)) (transferLiftIsEigenvector_of_periodsVanish hC2 hD2 hLg) (transferLatticeIndependent_of_stableLift hU4 hDa hLf)
    (pullbackMemLatticeSpan_holds hCT hDa hFu hC3 hBd hG4 hU4 hK1)
theorem latticeTransfer_of_countData_of_tateModuleLift (hCT : DimensionCount₃) (hC2 : C2) (hC3 : C3) (hD2 : D2) (hBd : Bd) (hG4 : G4) (hU4 : U4) (hK1 : K1)
    (hFu : SizeBounds₂) (hSp : DoubleDifferenceSpanStatement) (hLg : TransferLiftPeriodsVanish) (hLf : StableLiftStatement) : EquivariantMapCountData → TateModuleLiftStatement → LatticeTransferStatement :=
  fun hDa _ => latticeTransferStatement_holds hCT hC2 hC3 hD2 hBd hG4 hU4 hK1 hFu hSp hLg hLf hDa
end PadicSections.G.LocalCurveModels
