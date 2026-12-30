import Gln.Functoriality.SmallRank.Assembly.MainTheorems.SelbergRamanujan
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.PrincipalSeriesExponent
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.Main
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.Assembly.CuspForms.DefinitionComparison
namespace FinalTheorems
theorem theoremC : RamanujanSelberg.TotallyRealFunctorialityTheorem := RamanujanSelberg.main
theorem gl2 : GT.Main := GT.main
theorem gl2Mod : GT.MainMod := GT.mainMod
theorem artin : ArtinSatoTate.Artin := ArtinSatoTate.artin
theorem dedekind : ArtinSatoTate.Dedekind := ArtinSatoTate.dedekind
theorem satoTate : ArtinSatoTate.SatoTate := ArtinSatoTate.satoTate
theorem theoremCX : TotallyRealAndCMFunctoriality.FunctorialityTheorems := LocalLanglandsCorrespondence.Top.theoremC
theorem localLanglands : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
end FinalTheorems
