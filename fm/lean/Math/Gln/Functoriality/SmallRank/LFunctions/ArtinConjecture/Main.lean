import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.ArtinDedekind
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.RankTwoProducts
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.HeckeCharacterSatake
namespace ArtinSatoTate
theorem satoTate : SatoTate := satoTate_dir (dir plQ)
theorem symmetricPower_lFunctions_entire_nonvanishing : SymmetricPowerLFunctions₂ := symmetricPowerLFunctions_of (dir plQ)
theorem satoTate_and_satoTate_variant : ArtinStatement.SatoTate ∧ ArtinStatementVariant.SatoTate := ⟨satoTate_first_form_of_satoTate satoTate, satoTate_second_form_of_satoTate satoTate⟩
theorem main : Artin ∧ Dedekind ∧ SatoTate := ⟨artin, dedekind, satoTate⟩
end ArtinSatoTate
