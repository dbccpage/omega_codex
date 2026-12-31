import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.SkolemNoether
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.ClassSet
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.LatticeCocompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.OneDimensionalConstituents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
namespace QuaternionJacquetLanglands.U
theorem alg : Alg := QuaternionJacquetLanglands.alg
theorem wa : QuaternionWeakApproximation₂ := QuaternionJacquetLanglands.wa alg
theorem additiveStrongApproximation_holds₃ : AdditiveStrongApproximation := QuaternionJacquetLanglands.additiveStrongApproximation_holds₂
theorem cls : Cls := QuaternionJacquetLanglands.cls alg
theorem quaternion_lattice_cocompact : QuaternionUnitsCocompactLattice := QuaternionJacquetLanglands.quaternion_lattice_cocompact_of_classFinite alg cls
theorem mean : Mean := QuaternionJacquetLanglands.mean quaternion_lattice_cocompact
theorem ss : FormsAdmissibleSemisimple := QuaternionJacquetLanglands.ss alg cls mean
theorem emb : CMExtensionsEmbedInQuaternion := QuaternionJacquetLanglands.emb alg
theorem exQ : ExQ := QuaternionJacquetLanglands.exQ
theorem sa : NormOneStrongApproximation := QuaternionJacquetLanglands.sa alg wa cls additiveStrongApproximation_holds₃ emb
theorem one : One := QuaternionJacquetLanglands.one alg cls ss emb sa
theorem quaternion_facts_hold : Alg ∧ QuaternionWeakApproximation₂ ∧ AdditiveStrongApproximation ∧ Cls ∧ QuaternionUnitsCocompactLattice ∧ Mean ∧ FormsAdmissibleSemisimple ∧ CMExtensionsEmbedInQuaternion ∧ ExQ ∧ NormOneStrongApproximation ∧ One :=
  ⟨alg, wa, additiveStrongApproximation_holds₃, cls, quaternion_lattice_cocompact, mean, ss, emb, exQ, sa, one⟩
end QuaternionJacquetLanglands.U
