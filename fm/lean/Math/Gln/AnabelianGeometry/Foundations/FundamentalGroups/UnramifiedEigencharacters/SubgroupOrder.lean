import Mathlib

namespace PadicSections
namespace G

theorem card_subgroup_dvd_prime_pow_of_le {G : Type} [Group G] {l : ℕ} (hl : l.Prime) (n : ℕ)
    (hexp : ∀ g : G, g ^ (l ^ n) = 1) (E : Subgroup G) [Finite E] (h : ℕ)
    (hle : Nat.card E ≤ h) : Nat.card E ∣ l ^ h := by
  haveI := Fact.mk hl
  have hp : IsPGroup l E := fun g => ⟨n, Subtype.ext (by simpa using hexp (g : G))⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hp
  rw [hm]
  apply pow_dvd_pow
  have h1 : m < l ^ m := Nat.lt_pow_self hl.one_lt
  omega

theorem monoidHom_zmod_pow_eq_one {H : Type} [Group H] (N : ℕ) (ch : H →* Multiplicative (ZMod N)) :
    ch ^ N = 1 := by
  ext g
  rw [MonoidHom.pow_apply, MonoidHom.one_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end G
end PadicSections
