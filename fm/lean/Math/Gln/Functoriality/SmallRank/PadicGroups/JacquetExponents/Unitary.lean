import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Segments
import Gln.Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.FromCohomology
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option backward.isDefEq.respectTransparency false
namespace RamanujanSelberg
theorem unitary_jacquet_exponents : UnitaryJacquetSupportExponentZero := fun k _ π v h =>
  ((GT.smfCoh LocalLanglandsCorrespondence.Top.coh LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2 k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2).2.2.1.2
    (UnitaryJacquetExponent.sup (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v))
end RamanujanSelberg
