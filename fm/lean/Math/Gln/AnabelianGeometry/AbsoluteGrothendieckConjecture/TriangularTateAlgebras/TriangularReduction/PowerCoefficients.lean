import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open Polynomial

noncomputable section

theorem c_top_coeff {S : Type} [CommRing S] [NoZeroDivisors S] (p : ℕ) (hp : 1 < p) (Q : S[X])
    (s : S) (he : 0 < Q.natDegree) :
    (Q ^ p + Polynomial.C s * Q).coeff (p * Q.natDegree) = Q.leadingCoeff ^ p ∧
      ∀ n : ℕ, p * Q.natDegree < n → (Q ^ p + Polynomial.C s * Q).coeff n = 0 := by
  have hlt : Q.natDegree < p * Q.natDegree := by nlinarith
  refine ⟨?_, fun n hn => ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_pow_mul_natDegree,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, add_zero]
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), mul_zero, add_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (Q ^ p).natDegree ≤ p * Q.natDegree := Polynomial.natDegree_pow_le
      _ < n := hn

theorem c_coeff_ppow {S : Type} [CommRing S] [NoZeroDivisors S] (p : ℕ) (hp : 1 < p) (Q : S[X])
    (s : S) (m : ℕ) (hm : 1 ≤ m)
    (htop : ∀ n : ℕ, m < n → (Q ^ p + Polynomial.C s * Q).coeff n = 0) :
    ∃ μ : S, (Q ^ p + Polynomial.C s * Q).coeff m = μ ^ p ∧
      (¬ p ∣ m → (Q ^ p + Polynomial.C s * Q).coeff m = 0) := by
  have hp0 : p ≠ 0 := by omega
  by_cases he : Q.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero he]
    have : (Polynomial.C (Q.coeff 0) ^ p + Polynomial.C s * Polynomial.C (Q.coeff 0)).coeff m = 0 := by
      rw [← Polynomial.C_pow, ← Polynomial.C_mul, ← Polynomial.C_add, Polynomial.coeff_C,
        if_neg (by omega)]
    exact ⟨0, by rw [this, zero_pow hp0], fun _ => this⟩
  · have he' : 0 < Q.natDegree := Nat.pos_of_ne_zero he
    obtain ⟨h1, h2⟩ := c_top_coeff p hp Q s he'
    have hQ : Q ≠ 0 := by rintro rfl; simp at he
    have hle : p * Q.natDegree ≤ m := by
      by_contra hc
      have := htop (p * Q.natDegree) (by omega)
      rw [h1] at this
      exact pow_ne_zero p (Polynomial.leadingCoeff_ne_zero.2 hQ) this
    rcases hle.lt_or_eq with hl | hl
    · exact ⟨0, by rw [h2 m hl, zero_pow hp0], fun _ => h2 m hl⟩
    · refine ⟨Q.leadingCoeff, by rw [← hl, h1], fun hd => absurd ⟨_, hl.symm⟩ hd⟩

theorem c_pow_coeff_dvd {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {σ : Type}
    (μ : MvPolynomial σ k) (d : σ →₀ ℕ) (hd : MvPolynomial.coeff d (μ ^ p) ≠ 0) :
    ∀ w : σ, p ∣ d w := by
  classical
  induction μ using MvPolynomial.induction_on' generalizing d with
  | monomial j r =>
    rw [MvPolynomial.monomial_pow, CompatibilityTheory.MvPolynomial.coeff_monomial] at hd
    split_ifs at hd with h
    · intro w; rw [← h]; simp
    · exact absurd rfl hd
  | add a b ha hb =>
    rw [add_pow_char, CompatibilityTheory.MvPolynomial.coeff_add] at hd
    by_cases h : MvPolynomial.coeff d (a ^ p) = 0
    · rw [h, zero_add] at hd; exact hb d hd
    · exact ha d h

end

end AbsoluteGrothendieck.UltrametricPolydiscs
