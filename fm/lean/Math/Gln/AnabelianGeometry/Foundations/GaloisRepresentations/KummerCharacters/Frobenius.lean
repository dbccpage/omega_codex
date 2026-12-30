import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.FirstClauseFromFrobenius
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FrobeniusOrbits
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.PowerFixesField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusLift

noncomputable section

namespace PadicSections
namespace G

open HE

theorem frobeniusFixingFiniteExtension_holds : FrobeniusFixingFiniteExtension := by
  intro p hp ka K _ _ _ _ _ hK E hE
  obtain ⟨s, f, hf, hs⟩ := exists_aut_eq_frobenius_pow_on_kSet p hp ka K hK.2.2
  obtain ⟨m, hm, hsm⟩ := exists_pow_mem_fixingSubgroup E s
  refine ⟨s ^ m, hsm, f * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  intro x hx
  exact pow_apply_constant_eq_frobenius_pow s f hs hx m

end G
end PadicSections

end
