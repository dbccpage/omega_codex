import Gln.Functoriality.TensorProducts.Assembly.MainTotallyComplex
import Gln.Functoriality.TensorProducts.GlobalIntegral.Main
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
namespace TensorProductMainTheorems
theorem jointOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.Joint := FontaineMazurTheory.joint_of FontaineMazurTheory.exactU FontaineMazurTheory.towerPoleOrdersAllFields_holds
theorem joint : AutomorphicRepresentation.Joint := jointOf ModusPonensForm.ga1
theorem functoriality2 : AutomorphicRepresentation.FunctorialityWithTensorProducts := ⟨joint.1.1, joint.2.1⟩
theorem baseChangeAny : CyclicBaseChange.BaseChangeAny := CyclicBaseChange.C.baseChangeAny_of FontaineMazurTheory.towerPoleOrdersAllFields_holds
end TensorProductMainTheorems
