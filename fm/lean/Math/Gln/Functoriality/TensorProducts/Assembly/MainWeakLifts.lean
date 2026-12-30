import Gln.Functoriality.TensorProducts.Assembly.Main
import Gln.Functoriality.TensorProducts.Assembly.TensorRigidity
namespace TensorProductMainTheorems
theorem joint2Of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepresentation.FunctorialityWithTensorRigidity := ⟨jointOf hG, FontaineMazurTheory.mainTensorRigid_of hG (jointOf hG).2.1⟩
theorem joint2 : AutomorphicRepresentation.FunctorialityWithTensorRigidity := joint2Of ModusPonensForm.ga1
end TensorProductMainTheorems
