import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.LimitPointCount
import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.GeneralPrime

noncomputable section

universe u

namespace PadicSections
namespace H

def ExistsJacobianDataNineteen : Prop := ∃ (A : Type) (_ : AddCommGroup A) (D : JacobianGaloisData A),
  TEquiv D ∧ TorsionFixedOverNumberField D ∧ HasGaloisScalarOnPrimaryTorsion D ∧ AbelFunctionOfMultipleClass D ∧ TestCurveFundamentalGroupAtPrime 19 D ∧ ResidueTorsionUniformBound D

theorem test_final (hT : TransferStatement₂.{u}) (hH : HomothetyOfFixedTorsion) (hR : RigidityOfAbelWronskian) (hW : WronskianPointsFinite)
    (hC : CountOfChainAndReduction) (h5 : TChain5) (hG : B.SectionsUnramifiedLimitRigid) (hB : ThmGPure) (hJ : ExistsJacobianDataNineteen) :
    TestCurveFinitePoints.{u} := by
  obtain ⟨A, _, D, hE, hF, hS, hA, hP, hRs⟩ := hJ
  exact test_of_stages3 hT hH hR hW hC h5
    ⟨A, inferInstance, D, hE, hF, hS, hA, limitPoint_torsion_of_fundamentalGroupAtPrime 19 (by norm_num) D hG hB hP, hRs⟩

end H
end PadicSections

end
