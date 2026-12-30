import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement

namespace PadicSections
namespace G

theorem cgA1Index_holds : CharacterKerIndexPrime := by
  intro l F _ hl K χ hχ
  have : Fact l.Prime := ⟨hl⟩
  rw [Subgroup.index_map_subtype, Subgroup.index_ker]
  congr 1
  have hcard : Nat.card (Multiplicative (ZMod l)) = l := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    exact ZMod.card l
  have : Fact (Nat.card (Multiplicative (ZMod l))).Prime := by rw [hcard]; exact ⟨hl⟩
  rcases χ.range.eq_bot_or_eq_top_of_prime_card with h | h
  · exact absurd (MonoidHom.range_eq_bot_iff.mp h) hχ
  · rw [h, Subgroup.card_top, hcard]

end G
end PadicSections
