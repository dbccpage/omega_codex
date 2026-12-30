import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.PrimeNineteen
import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.FundamentalGroupData

noncomputable section

universe u

namespace PadicSections
namespace H

def TJacGeo : Prop := ∃ (A : Type) (_ : AddCommGroup A) (D : JacobianGaloisData A),
  TEquiv D ∧ TorsionFixedOverNumberField D ∧ HasGaloisScalarOnPrimaryTorsion D ∧ AbelFunctionOfMultipleClass D ∧ TPiGeo 19 D ∧ ResidueTorsionUniformBound D

theorem test_final2 (hT : TransferStatement₂.{u}) (hH : HomothetyOfFixedTorsion) (hR : RigidityOfAbelWronskian) (hW : WronskianPointsFinite)
    (hC : CountOfChainAndReduction) (h5 : TChain5) (hG : B.SectionsUnramifiedLimitRigid) (hB : ThmGPure) (h3 : CocycleCoboundaryDichotomy 19)
    (hJ : TJacGeo) : TestCurveFinitePoints.{u} := by
  obtain ⟨A, _, D, hE, hF, hS, hA, hP, hRs⟩ := hJ
  exact test_final hT hH hR hW hC h5 hG hB
    ⟨A, inferInstance, D, hE, hF, hS, hA, fundamentalGroupAtPrime_of_geometric 19 (by norm_num) (by decide) D h3 hP, hRs⟩

end H
end PadicSections

end
