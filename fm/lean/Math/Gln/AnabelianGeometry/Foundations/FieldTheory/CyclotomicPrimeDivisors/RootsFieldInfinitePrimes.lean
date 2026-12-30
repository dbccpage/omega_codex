import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.RootsFieldCard
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.DegreeDivisibility

namespace PadicSections
namespace G

open HE

theorem infinite_primes_dvd_card_rootsField_sub_one (F : Type) [Field F] (l : ℕ) (hl : l.Prime)
    (hz : ∀ a : ℕ, ∃ z : F, IsPrimitiveRoot z (l ^ a)) :
    {r : ℕ | r.Prime ∧ r ≠ l ∧ ∃ b, 1 ≤ b ∧ r ∣ Nat.card (rootsField F l b) - 1}.Infinite := by
  by_cases hinf : ∃ b, 1 ≤ b ∧ ¬ Finite (rootsField F l b)
  · obtain ⟨b, hb, hnf⟩ := hinf
    have : Infinite (rootsField F l b) := not_finite_iff_infinite.mp hnf
    have h0 : Nat.card (rootsField F l b) = 0 := Nat.card_eq_zero_of_infinite
    refine (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton l)).mono ?_
    rintro r ⟨hr, hrl⟩
    exact ⟨hr, hrl, b, hb, by rw [h0]; simp⟩
  · push Not at hinf
    have hex : ∀ b, ∃ c, 1 ≤ b → Nat.card (rootsField F l b) = ringChar F ^ c := by
      intro b
      by_cases hb : 1 ≤ b
      · obtain ⟨c, hc, -⟩ := card_rootsField_eq_ringChar_pow F l b (hinf b hb)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose c hc using hex
    have hq : (ringChar F).Prime := by
      obtain ⟨_, _, h⟩ := card_rootsField_eq_ringChar_pow F l 1 (hinf 1 le_rfl)
      exact h
    have hdiv : ∀ b, 1 ≤ b → l ^ b ∣ ringChar F ^ c b - 1 := by
      intro b hb
      rw [← hc b hb]
      obtain ⟨z, hz'⟩ := hz b
      exact pow_dvd_card_rootsField_sub_one F l b (hinf b hb) z hz' hl.pos
    refine (infinite_primes_dvd_pow_prime_pow_sub_one (ringChar F) l hq.two_le hl).mono ?_
    rintro r ⟨hr, hrl, k, hk⟩
    obtain ⟨b, hb, t, ht⟩ := exists_pow_dvd_exponent_of_pow_dvd_sub_one (ringChar F) l hq hl c hdiv k
    refine ⟨hr, hrl, b, hb, dvd_trans hk ?_⟩
    rw [hc b hb, ht, pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (ringChar F ^ (l ^ k)) 1 t

end G
end PadicSections
