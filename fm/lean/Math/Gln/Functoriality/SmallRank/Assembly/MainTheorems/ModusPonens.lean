import Gln.Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
namespace ModusPonensForm
theorem theoremC_of_GA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.RamanujanSelberg.TotallyRealFunctorialityTheorem := ModusPonensForm.ConditionalMainTheorem.main
theorem gl2_of_GA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.GT.Main := ModusPonensForm.ConditionalTransfers.mainCoh
theorem gl2_mod_of_GA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.GT.MainMod := ModusPonensForm.ConditionalTransfers.mainMod
theorem artin_of_GA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.ArtinSatoTate.Artin := ModusPonensForm.ArtinDedekindSatoTate.artin
theorem dedekind_of_GA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.ArtinSatoTate.Dedekind := ModusPonensForm.ArtinDedekindSatoTate.dedekind
theorem satoTate_of_GA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.ArtinSatoTate.SatoTate := ModusPonensForm.ArtinDedekindSatoTate.satoTate
theorem localLanglands_of_GA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → _root_.AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃
theorem theoremC : _root_.RamanujanSelberg.TotallyRealFunctorialityTheorem := theoremC_of_GA1 ga1
theorem gl2 : _root_.GT.Main := gl2_of_GA1 ga1
theorem gl2Mod : _root_.GT.MainMod := gl2_mod_of_GA1 ga1
theorem artin : _root_.ArtinSatoTate.Artin := artin_of_GA1 ga1
theorem dedekind : _root_.ArtinSatoTate.Dedekind := dedekind_of_GA1 ga1
theorem satoTate : _root_.ArtinSatoTate.SatoTate := satoTate_of_GA1 ga1
theorem theoremCX : _root_.TotallyRealAndCMFunctoriality.FunctorialityTheorems := main_theorem_of_hypothesis ga1
theorem localLanglands : _root_.AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := localLanglands_of_GA1 ga1
end ModusPonensForm
