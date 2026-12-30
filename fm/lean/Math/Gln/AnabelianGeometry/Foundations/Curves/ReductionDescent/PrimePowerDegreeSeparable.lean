import Mathlib

namespace PadicSections
namespace G

theorem isSeparable_of_finrank_eq_prime_pow (k K : Type) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] (l a : ℕ) (hl : l.Prime) (hl0 : (l : k) ≠ 0)
    (hd : Module.finrank k K = l ^ a) : Algebra.IsSeparable k K := by
  rw [isSeparable_iff_finInsepDegree_eq_one]
  obtain ⟨q, hq⟩ : ∃ q, ringExpChar k = q := ⟨_, rfl⟩
  have hE : ExpChar k q := ringExpChar.of_eq hq
  obtain ⟨n, hn⟩ := finInsepDegree_eq_pow k K q
  have hdvd : Field.finInsepDegree k K ∣ l ^ a := by
    rw [← hd, ← Field.finSepDegree_mul_finInsepDegree]
    exact dvd_mul_left _ _
  rw [hn] at hdvd ⊢
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · simp [h0]
  cases hE with
  | zero => simp
  | prime hp =>
    exfalso
    have h1 : q ∣ l ^ a := (dvd_pow_self q hpos.ne').trans hdvd
    have h2 : q ∣ l := hp.dvd_of_dvd_pow h1
    have h3 : q = l := (Nat.prime_dvd_prime_iff_eq hp hl).1 h2
    subst h3
    exact hl0 (CharP.cast_eq_zero k q)

end G
end PadicSections
