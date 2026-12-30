import Gln.Functoriality.TensorProducts.Assembly.Blocks
import Gln.Functoriality.TensorProducts.Statements.Joint
import Gln.Functoriality.TensorProducts.JacquetIntegral.Main
import Gln.Functoriality.TensorProducts.SphericalComponent.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
import Gln.Functoriality.SmallRank.Assembly.MainTheorems.Main
namespace FontaineMazurTheory
theorem parentOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepresentation.Parent := ⟨AutomorphicRepresentation.functorialityOf hG, Maass.final, FinalTheorems.gl2, FinalTheorems.gl2Mod, FinalTheorems.theoremC, FinalTheorems.artin,
  FinalTheorems.dedekind, FinalTheorems.satoTate⟩
theorem jointC_of (e : ExactU) (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepresentation.FunctorialityTensorTotallyComplex :=
  ⟨parentOf hG, mainTensorC_of hG (blocks_of jStd e sphericalComponentReplacement_holds), (AutomorphicRepresentation.allChecksOf hG).2.1.2.1, AutomorphicRepComparison.langlandsConv⟩
theorem joint_of (e : ExactU) (z : TowerPoleOrdersAllFields) (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepresentation.Joint :=
  ⟨parentOf hG, mainTensor_of hG (blocks_of jStd e sphericalComponentReplacement_holds) z, (AutomorphicRepresentation.allChecksOf hG).2.1.2.1, AutomorphicRepComparison.langlandsConv⟩
end FontaineMazurTheory
