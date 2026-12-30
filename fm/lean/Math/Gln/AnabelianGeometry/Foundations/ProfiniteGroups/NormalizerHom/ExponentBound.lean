import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ExponentDivisibility.Main

namespace PadicSections
namespace G
namespace NormalizerHomExponentBound

private theorem aux {Nm Γ : Type} [Group Nm] [Group Γ] [Fintype Γ] (n : ℕ)
    (hn : Fintype.card Γ = n) (d₀ d₁ e : ℕ) (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁) (he : 1 ≤ e)
    (hfac : ∀ r : ℕ, r.Prime → r ∣ n → d₀.factorization r < e ∧ (n * d₁).factorization r < e)
    (deg be : Nm →* Multiplicative (ZMod (∏ r ∈ n.primeFactors, r ^ e)))
    (om : Nm →* Γ) (B : Subgroup Nm) (t₀ b : Nm)
    (ht₀ : Multiplicative.toAdd (deg t₀) = (d₀ : ZMod _)) (hb : b ∈ B)
    (hbd : Multiplicative.toAdd (deg b) = (d₁ : ZMod _))
    (hi : ∀ t : Nm, ∃ i : ℕ, (i : ZMod _) * Multiplicative.toAdd (be t) =
      Multiplicative.toAdd (deg t) ∧ (t ∈ B → om t ^ i = 1)) :
    ∀ t ∈ B, om t ^ d₀ = 1 := by
  subst hn
  exact freeT5_holds Nm Γ d₀ d₁ e hd₀ hd₁ he hfac deg be om B t₀ b ht₀ hb hbd hi

theorem free' {Nm Γ : Type} [Group Nm] [Group Γ] [Finite Γ] (d₀ d₁ c e M : ℕ)
    (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁) (hc : Nat.card Γ = c) (he : e = d₀ + c * d₁)
    (hM : M = ∏ r ∈ c.primeFactors, r ^ e)
    (deg be : Nm →* Multiplicative (ZMod M))
    (om : Nm →* Γ) (B : Subgroup Nm) (t₀ b : Nm)
    (ht₀ : Multiplicative.toAdd (deg t₀) = (d₀ : ZMod _)) (hb : b ∈ B)
    (hbd : Multiplicative.toAdd (deg b) = (d₁ : ZMod _))
    (hi : ∀ t : Nm, ∃ k : ℤ, (k : ZMod _) * Multiplicative.toAdd (be t) =
      Multiplicative.toAdd (deg t) ∧ (t ∈ B → om t ^ k = 1)) :
    ∀ t ∈ B, om t ^ d₀ = 1 := by
  let _ := Fintype.ofFinite Γ
  have hc0 : 0 < c := hc ▸ Nat.card_pos
  have hM0 : 0 < M := hM ▸ Finset.prod_pos fun r hr =>
    pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
  have hi' : ∀ t : Nm, ∃ i : ℕ, (i : ZMod M) * Multiplicative.toAdd (be t) =
      Multiplicative.toAdd (deg t) ∧ (t ∈ B → om t ^ i = 1) := by
    intro t
    obtain ⟨k, hk1, hk2⟩ := hi t
    have hm0 : (0 : ℤ) < ((M * c : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hM0 hc0
    have hnn : 0 ≤ k % ((M * c : ℕ) : ℤ) := Int.emod_nonneg k hm0.ne'
    refine ⟨(k % ((M * c : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have e1 : (((k % ((M * c : ℕ) : ℤ)).toNat : ℕ) : ZMod M) = (k : ZMod M) := by
        have h0 : (((k % ((M * c : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
            k - ((M * c : ℕ) : ℤ) * (k / ((M * c : ℕ) : ℤ)) := by
          rw [Int.toNat_of_nonneg hnn, Int.emod_def]
        have h' : ((((k % ((M * c : ℕ) : ℤ)).toNat : ℕ) : ℤ) : ZMod M) =
            ((k - ((M * c : ℕ) : ℤ) * (k / ((M * c : ℕ) : ℤ)) : ℤ) : ZMod M) := by
          rw [h0]
        rw [Int.cast_natCast] at h'
        rw [h']
        push_cast
        rw [ZMod.natCast_self]
        ring
      rw [e1]
      exact hk1
    · intro htB
      have hk := hk2 htB
      have hpow : om t ^ (M * c) = 1 := by
        rw [pow_mul', ← hc, pow_card_eq_one', one_pow]
      have : om t ^ (((k % ((M * c : ℕ) : ℤ)).toNat : ℕ) : ℤ) = 1 := by
        rw [Int.toNat_of_nonneg hnn, Int.emod_def, zpow_sub, zpow_mul, zpow_natCast, hpow,
          one_zpow, hk, one_mul, inv_one]
      rwa [zpow_natCast] at this
  subst hM he
  exact aux c (Fintype.card_eq_nat_card.trans hc) d₀ d₁ _ hd₀ hd₁ (by omega)
    (fun r _ _ => by
      have h1 := Nat.factorization_lt r (show d₀ ≠ 0 by omega)
      have h2 := Nat.factorization_lt r (show c * d₁ ≠ 0 by positivity)
      constructor <;> omega) deg be om B t₀ b ht₀ hb hbd hi'

end NormalizerHomExponentBound
end G
end PadicSections
