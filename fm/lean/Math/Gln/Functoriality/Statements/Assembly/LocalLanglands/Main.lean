import Gln.Functoriality.Statements.Assembly.LocalLanglands.Tempered
import Gln.Functoriality.Statements.Assembly.LocalLanglands.TransposeInverse
import Gln.Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
namespace LocalCorrespondence
theorem llc_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LLC := local_langlands_of_supercuspidal_correspondence (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
theorem mod_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MOD := MOD_of_supercuspidalCorrespondenceExists (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
theorem llc_localField_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ := llc_localField_of_supercuspidal_correspondence (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
theorem harmonic_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Harmonic := harmonicS (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
theorem further_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Further := furtherS (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
theorem llc_all_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : LLC ∧ Checks ∧ Harmonic ∧ Further ∧ LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ :=
  ⟨llc_of_GA1 hG, checks, harmonic_of_GA1 hG, further_of_GA1 hG, llc_localField_of_GA1 hG⟩
end LocalCorrespondence
