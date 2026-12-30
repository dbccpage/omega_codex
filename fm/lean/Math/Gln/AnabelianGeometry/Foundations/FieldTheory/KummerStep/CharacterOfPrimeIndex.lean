import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CharacterOfPrimeIndex

theorem char_of_index {G : Type} [Group G] {l : ℕ} (hl : l.Prime) (N : Subgroup G) [N.Normal]
    (hN : N.index = l) : ∃ χ : G →* Multiplicative (ZMod l), χ.ker = N := by
  haveI : Fact l.Prime := ⟨hl⟩
  have h1 : Nat.card (G ⧸ N) = l := by rw [← Subgroup.index_eq_card, hN]
  have h2 : Nat.card (Multiplicative (ZMod l)) = l := by
    rw [Nat.card_eq_fintype_card]; simp
  let e := mulEquivOfPrimeCardEq h1 h2
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' N), ?_⟩
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  constructor
  · intro h
    have : (QuotientGroup.mk' N x) = 1 := by
      apply e.injective; rw [h, map_one]
    exact (QuotientGroup.eq_one_iff x).mp this
  · intro h
    rw [show (QuotientGroup.mk' N x) = 1 from (QuotientGroup.eq_one_iff x).mpr h, map_one]

end CharacterOfPrimeIndex
end G
end PadicSections
