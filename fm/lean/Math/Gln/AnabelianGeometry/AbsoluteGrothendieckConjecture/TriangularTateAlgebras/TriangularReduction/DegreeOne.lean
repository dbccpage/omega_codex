import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.TaylorCoefficients

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open Polynomial

noncomputable section

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {τ : Type}

theorem c_core (P : Polynomial (MvPolynomial τ k)) (hM : 1 ≤ P.natDegree)
    (hbad : p ∣ P.natDegree → ∀ d : τ →₀ ℕ, (∀ w : τ, p ∣ d w) →
      MvPolynomial.coeff d (P.coeff P.natDegree) = 0)
    (Q : Polynomial (Polynomial (MvPolynomial τ k))) (s : Polynomial (MvPolynomial τ k))
    (hD : Polynomial.taylor Polynomial.X (P.map Polynomial.C) - Polynomial.C P -
      P.map (Polynomial.C.comp ((algebraMap k (MvPolynomial τ k)).comp MvPolynomial.constantCoeff)) =
        Q ^ p + Polynomial.C s * Q) :
    P.natDegree = 1 ∧ ∃ κ : k, κ ≠ 0 ∧ P.coeff 1 = MvPolynomial.C κ := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  set χ := (Polynomial.C.comp ((algebraMap k (MvPolynomial τ k)).comp MvPolynomial.constantCoeff))
    with hχdef
  have hχ : ∀ r, χ r = Polynomial.C (MvPolynomial.C (MvPolynomial.constantCoeff r)) := by
    intro r; simp [χ]
  set D := Polynomial.taylor Polynomial.X (P.map Polynomial.C) - Polynomial.C P - P.map χ with hDdef
  have hcoeff : ∀ m, 1 ≤ m →
      D.coeff m = (Polynomial.taylor Polynomial.X (P.map Polynomial.C)).coeff m - χ (P.coeff m) := by
    intro m hm
    rw [hDdef, coeff_sub, coeff_sub, coeff_C, if_neg (by omega), sub_zero, coeff_map]
  have htop : ∀ n, P.natDegree < n → D.coeff n = 0 := by
    intro n hn
    rw [hcoeff n (by omega), c_taylor_coeff_gt P n hn, coeff_eq_zero_of_natDegree_lt hn, map_zero,
      sub_zero]
  have hP0 : P ≠ 0 := by rintro rfl; simp at hM
  have ha : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hP0
  have hMc : D.coeff P.natDegree = Polynomial.C (P.coeff P.natDegree -
      MvPolynomial.C (MvPolynomial.constantCoeff (P.coeff P.natDegree))) := by
    rw [hcoeff _ hM, c_taylor_coeff_top, hχ, C_sub]
  obtain ⟨μ, hμ, hnd⟩ := c_coeff_ppow p hp1 Q s P.natDegree hM (by rw [← hD]; exact htop)
  rw [← hD] at hμ hnd
  by_cases hpM : p ∣ P.natDegree
  · exfalso
    rw [hMc] at hμ
    have hdeg : μ.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hμ
      rw [natDegree_C, natDegree_pow] at this
      rcases Nat.mul_eq_zero.1 this.symm with h | h
      · omega
      · exact h
    rw [eq_C_of_natDegree_eq_zero hdeg, ← C_pow] at hμ
    have hl := C_injective hμ
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 ha
    apply hd (hbad hpM d ?_)
    have he : P.coeff P.natDegree = MvPolynomial.C (MvPolynomial.constantCoeff (P.coeff P.natDegree))
        + (μ.coeff 0) ^ p := by rw [← hl]; ring
    by_cases hd0 : d = 0
    · intro w; simp [hd0]
    · rw [he, MvPolynomial.coeff_add, MvPolynomial.coeff_C, if_neg (Ne.symm hd0), zero_add] at hd
      exact c_pow_coeff_dvd p _ d hd
  · have hz0 := hnd hpM
    have hz : P.coeff P.natDegree =
        MvPolynomial.C (MvPolynomial.constantCoeff (P.coeff P.natDegree)) := by
      rw [hMc, C_eq_zero, sub_eq_zero] at hz0; exact hz0
    set κ := MvPolynomial.constantCoeff (P.coeff P.natDegree)
    have hκ : κ ≠ 0 := by intro h; apply ha; rw [hz, h, map_zero]
    by_cases hM1 : P.natDegree = 1
    · refine ⟨hM1, κ, hκ, ?_⟩
      have := hz; rw [hM1] at this; exact this
    · exfalso
      obtain ⟨N, hN⟩ : ∃ N, P.natDegree = N + 1 := ⟨P.natDegree - 1, by omega⟩
      have hN1 : 1 ≤ N := by omega
      have htop' : ∀ n, N < n → D.coeff n = 0 := by
        intro n hn
        rcases Nat.lt_or_ge (N + 1) n with h | h
        · exact htop n (by omega)
        · have : n = P.natDegree := by omega
          rw [this]; exact hz0
      obtain ⟨ν, hν, _⟩ := c_coeff_ppow p hp1 Q s N hN1 (by rw [← hD]; exact htop')
      rw [← hD] at hν
      have hcN : P.coeff (N + 1) = MvPolynomial.C κ := by rw [← hN]; exact hz
      have hDN : D.coeff N = Polynomial.C (MvPolynomial.C (((N + 1 : ℕ) : k) * κ)) * Polynomial.X +
          Polynomial.C (P.coeff N - MvPolynomial.C (MvPolynomial.constantCoeff (P.coeff N))) := by
        rw [hcoeff N hN1, c_taylor_coeff_sub P N hN, hχ, hcN, C_sub, MvPolynomial.C_mul,
          map_natCast]
        ring
      have hne : ((N + 1 : ℕ) : k) * κ ≠ 0 := by
        refine mul_ne_zero ?_ hκ
        rw [Ne, CharP.cast_eq_zero_iff k p]
        rwa [hN] at hpM
      have h1 : (D.coeff N).natDegree = 1 := by
        rw [hDN, natDegree_add_C, natDegree_C_mul_X]
        intro h; apply hne; exact MvPolynomial.C_injective _ _ (by rw [h, map_zero])
      rw [hν, natDegree_pow] at h1
      have := Nat.eq_one_of_mul_eq_one_right h1
      omega

end

end AbsoluteGrothendieck.UltrametricPolydiscs
