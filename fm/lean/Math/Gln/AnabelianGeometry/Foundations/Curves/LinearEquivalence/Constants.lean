import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerHypotheses

noncomputable section

namespace PadicSections
namespace G

open B

theorem prime_not_dvd_card_of_natCast_ne_zero (ka : Type) [Field ka] [Finite ka] (l : ℕ) (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) : ¬ l ∣ Nat.card ka := by
  intro h
  letI := Fintype.ofFinite ka
  obtain ⟨p, hp⟩ := CharP.exists ka
  obtain ⟨n, hpp, hn⟩ := FiniteField.card ka p
  rw [Nat.card_eq_fintype_card, hn] at h
  have h1 : l ∣ p := hl.dvd_of_dvd_pow h
  have h2 : l = p := (Nat.prime_dvd_prime_iff_eq hl hpp).1 h1
  apply hl0
  rw [h2]
  exact CharP.cast_eq_zero ka p

theorem rootOfUnity_pow_pow_sub_one_eq_self {Om : Type} [Field Om] (q l : ℕ) (hl : l.Prime) (hq : ¬ l ∣ q)
    (x : Om) (hx : x ^ l = 1) : x ^ (q ^ (l - 1)) = x := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hq0 : (q : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hq
  have h1 : ((q ^ (l - 1) : ℕ) : ZMod l) = 1 := by
    push_cast; exact ZMod.pow_card_sub_one_eq_one hq0
  have h2 : q ^ (l - 1) % l = 1 := by
    have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one] at this
  have h3 : q ^ (l - 1) = l * (q ^ (l - 1) / l) + 1 := by
    have := Nat.div_add_mod (q ^ (l - 1)) l
    omega
  rw [h3, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]

theorem rootOfUnity_mem_constSet {ka K : Type} [Field ka] [Finite ka] [Field K] (l : ℕ) (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) (x : M ka K l) (hx : x ^ l = 1) :
    (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) := by
  refine ⟨l - 1, by have := hl.two_le; omega, ?_⟩
  have hx' : (x : AlgebraicClosure K) ^ l = 1 := by
    rw [← IntermediateField.coe_pow, hx]; rfl
  exact rootOfUnity_pow_pow_sub_one_eq_self _ l hl (prime_not_dvd_card_of_natCast_ne_zero ka l hl hl0) _ hx'

theorem mem_delta_iff_actsAs_zero₂ {ka K : Type} [Finite ka] [Field K] {l : ℕ} (g : Gal ka K l) :
    g ∈ Delta ka K l ↔ ActsAs ka K l g 0 := by
  constructor
  · intro h x hx
    rw [pow_zero, pow_one]; exact h x hx
  · intro h x hx
    have := h x hx
    rwa [pow_zero, pow_one] at this

end G
end PadicSections

end
