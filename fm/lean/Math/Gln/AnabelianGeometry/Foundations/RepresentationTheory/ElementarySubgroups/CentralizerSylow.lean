import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.SylowConjugateCount

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Subgroup

noncomputable def CentralizerSylow {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (s : G) :
    Subgroup G :=
  ((Classical.arbitrary (Sylow q (centralizer {s})) : Sylow q (centralizer {s})) :
    Subgroup (centralizer {s})).map (centralizer {s}).subtype

theorem coe_mem_centralizerSylow_iff {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (s : G)
    (c : centralizer {s}) :
    (c : G) ∈ CentralizerSylow q s ↔
      c ∈ ((Classical.arbitrary (Sylow q (centralizer {s})) : Sylow q (centralizer {s})) :
        Subgroup (centralizer {s})) :=
  Subgroup.mem_map_iff_mem Subtype.val_injective

theorem pow_primePow_eq_one_of_card_eq_of_coprime {G : Type} [Group G] [Finite G] (q : ℕ) (hq : q.Prime) (k M : ℕ)
    (hKM : q ^ k * M = Nat.card G) (hcop : Nat.Coprime q M) (g : G) (n : ℕ)
    (hg : g ^ (q ^ n) = 1) : g ^ (q ^ k) = 1 := by
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).1 (orderOf_dvd_of_pow_eq_one hg)
  have h1 : q ^ i ∣ q ^ k * M := by rw [hKM, ← hi]; exact orderOf_dvd_natCard g
  have h2 : q ^ i ∣ q ^ k := (Nat.Coprime.pow_left i hcop).dvd_of_dvd_mul_right h1
  exact orderOf_dvd_iff_pow_eq_one.1 (hi ▸ h2)

theorem commute_of_mem_centralizerSylow {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (s : G)
    (b : G) (hb : b ∈ CentralizerSylow q s) : Commute s b := by
  obtain ⟨c, -, rfl⟩ := Subgroup.mem_map.1 hb
  exact (mem_centralizer_singleton_iff.1 c.2).symm

theorem pow_prime_pow_eq_one_of_mem_centralizerSylow {G : Type} [Group G] [Finite G] (q : ℕ) [hq : Fact q.Prime] (k M : ℕ)
    (hKM : q ^ k * M = Nat.card G) (hcop : Nat.Coprime q M) (s : G)
    (b : G) (hb : b ∈ CentralizerSylow q s) : b ^ (q ^ k) = 1 := by
  obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hb
  obtain ⟨n, hn⟩ := (Sylow.isPGroup' _) ⟨c, hc⟩
  apply pow_primePow_eq_one_of_card_eq_of_coprime q hq.out k M hKM hcop _ n
  have := Subtype.ext_iff.1 (Subtype.ext_iff.1 hn)
  simpa using this

theorem eq_one_of_mem_zpowers_of_mem_centralizerSylow {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (k M : ℕ)
    (hKM : q ^ k * M = Nat.card G) (hcop : Nat.Coprime q M) (s : G) (hs : s ^ M = 1) :
    ∀ a ∈ zpowers s, a ∈ CentralizerSylow q s → a = 1 := by
  intro a ha hb
  have h1 : a ^ M = 1 := orderOf_dvd_iff_pow_eq_one.1
    ((orderOf_dvd_of_mem_zpowers ha).trans (orderOf_dvd_of_pow_eq_one hs))
  have h2 := pow_prime_pow_eq_one_of_mem_centralizerSylow q k M hKM hcop s a hb
  exact (pow_eq_one_iff_of_coprime (Nat.Coprime.pow_right k hcop.symm)).1 ⟨h1, h2⟩

theorem isNilpotent_centralizerSylow {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (s : G) :
    Group.IsNilpotent (CentralizerSylow q s) :=
  ((Sylow.isPGroup' _).map (centralizer {s}).subtype).isNilpotent

theorem card_centralizerSylow {G : Type} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] (s : G) :
    Nat.card (CentralizerSylow q s) =
      Nat.card ((Classical.arbitrary (Sylow q (centralizer {s})) : Sylow q (centralizer {s})) :
        Subgroup (centralizer {s})) :=
  Subgroup.card_map_of_injective Subtype.val_injective

end GreenBrauerCharacters
end G
end PadicSections
