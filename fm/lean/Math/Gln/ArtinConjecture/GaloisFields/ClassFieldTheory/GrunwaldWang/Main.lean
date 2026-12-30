import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.CharacterExtension
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.LocalGlobalPowers
set_option autoImplicit false
namespace ArtinGalois.LocalGlobalCompatibilityInputs
open ArtinGaloisProofs.GrunwaldWangTheorem

theorem grunwaldWang_holds : GrunwaldWangPrimeDegree := by
  intro F _ _ p S B ξ hp hB hξc hξp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hTS, hKA⟩ := exists_finset_pow_of_local_pow p hp S
  obtain ⟨U, hU, hker⟩ := keyB p hp.pos S T hTS B hB ξ hξc hξp hKA
  obtain ⟨χ, hc, hP, -, hpow, hext⟩ := ext_char p B (princ F).range U hU ξ hker
  exact ⟨χ, ⟨hc, fun y => hP _ ⟨y, rfl⟩⟩, hpow, hext⟩

end ArtinGalois.LocalGlobalCompatibilityInputs
