import Gln.Functoriality.AdmissibleClasses.MainClauses.Clauses
import Gln.Functoriality.AdmissibleClasses.MainClauses.TensorClause
open NumberField
set_option linter.unusedVariables false
namespace AdmissibleClasses.P
variable {Ad : ∀ (K : Type) [Field K], Prop} {𝒞 : CharactersWithLocalConditions.Fld → Prop}
theorem mainTensor (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (d : MainClauseHypotheses 𝒞) (md : Mod Ad 𝒞) : AutomorphicRepresentation.Par.TensorProductsOverClass Ad := by
  refine ⟨LocalCorrespondence.llc_of_GA1 hG, fun a ε rec hL F _ _ hF => ?_⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  have B := FontaineMazurTheory.blocks_of FontaineMazurTheory.jStd FontaineMazurTheory.exactU FontaineMazurTheory.sphericalComponentReplacement_holds
  exact FontaineMazurTheory.TensorBlocksOverClass.asTop hG B.tw B.trR B.trP a ε rec hL k F σ (((main hG d md).2.2 a ε rec hL).2.2.1 F hF).1
    (FontaineMazurTheory.TensorBlocksOverClass.asCore hG d B.aut B.jac B.blk FontaineMazurTheory.TensorBlocksOverClass.niceT B.exa B.sphericalReplacement FontaineMazurTheory.TensorBlocksOverClass.tensorSphericityOverClass_holds B.unr k (md k F σ hF) (FontaineMazurTheory.towerPoleOrdersAllFields_holds k))
theorem mainTensorRigid (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (d : MainClauseHypotheses 𝒞) (md : Mod Ad 𝒞) : AutomorphicRepresentation.Par.TensorRigidityOverClass Ad :=
  fun a ε rec hL F _ _ hF => FontaineMazurTheory.tensorRigid_of hG hL F ((mainTensor hG d md).2 a ε rec hL F hF)
theorem joint2 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (d : MainClauseHypotheses 𝒞) (md : Mod Ad 𝒞) (c : AutomorphicRepresentation.Par.CuspidalityCriteriaOverClass Ad) : AutomorphicRepresentation.Par.FunctorialityAndRigidityOverClass Ad :=
  have J := TensorProductMainTheorems.jointOf hG
  ⟨⟨⟨⟨main hG d md, J.1.1.2.1, c⟩, J.1.2⟩, mainTensor hG d md, J.2.2⟩, mainTensorRigid hG d md⟩
theorem joint2_adm (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepresentation.FunctorialityWithTensorRigidity := AutomorphicRepresentation.joint2_eq ▸ joint2 hG (classProperties_admissible hG) mod_adm (TransferCuspidality.repG hG)
end AdmissibleClasses.P
