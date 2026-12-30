import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.PolynomialInvariants

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.Lc Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {O : ValuationSubring Ω}

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] in
theorem one_lt_valuation_X_at_infinity (hO : AtI K O) : 1 < O.valuation (algebraMap (RatFunc K) Ω RatFunc.X) :=
  not_le.1 (mt (O.valuation_le_one_iff _).1 hO.2)

theorem one_le_valuation_ev_at_infinity (hO : AtI K O) : ∀ (n : ℕ) (P : (AA K Ω)[X]), P.natDegree = n → P ≠ 0 →
    1 ≤ O.valuation (ev K Ω P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hP
  have hx := one_lt_valuation_X_at_infinity hO
  have hc1 : ∀ c : AA K Ω, O.valuation (algebraMap (AA K Ω) Ω c) ≤ 1 := fun c =>
    (O.valuation_le_one_iff _).2 (lc_alg_mem hO.1 (mem_algebraicClosure_iff.1 c.2))
  by_cases h0 : n = 0
  · rw [eq_C_of_natDegree_eq_zero (hn.trans h0)] at hP ⊢
    have hc : P.coeff 0 ≠ 0 := fun h => hP (by rw [h, C_0])
    have he : ev K Ω (C (P.coeff 0)) = algebraMap (AA K Ω) Ω (P.coeff 0) := by simp [ev]
    rw [he]
    exact not_lt.1 fun h => lc_alg_unit hO.1 (mem_algebraicClosure_iff.1 (P.coeff 0).2)
      ((map_ne_zero (algebraMap (AA K Ω) Ω)).2 hc) ((O.mem_nonunits_iff).2 h)
  · have hd : P.divX ≠ 0 := by
      intro h
      rw [divX_eq_zero_iff] at h
      rw [h, natDegree_C] at hn
      exact h0 hn.symm
    have hlt : P.divX.natDegree < n := by rw [natDegree_divX_eq_natDegree_tsub_one, hn]; omega
    have h1 := ih _ hlt _ rfl hd
    have h5 : O.valuation (algebraMap (RatFunc K) Ω RatFunc.X) ≤
        O.valuation (ev K Ω P.divX * algebraMap (RatFunc K) Ω RatFunc.X) := by
      rw [map_mul]
      calc _ = 1 * O.valuation (algebraMap (RatFunc K) Ω RatFunc.X) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_left h1 _
    have h2 : O.valuation (algebraMap (AA K Ω) Ω (P.coeff 0)) <
        O.valuation (ev K Ω P.divX * algebraMap (RatFunc K) Ω RatFunc.X) :=
      lt_of_lt_of_le (lt_of_le_of_lt (hc1 _) hx) h5
    have h3 : ev K Ω P = ev K Ω P.divX * algebraMap (RatFunc K) Ω RatFunc.X +
        algebraMap (AA K Ω) Ω (P.coeff 0) := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp [ev]
    rw [h3, Valuation.map_add_eq_of_lt_left _ h2]
    exact le_trans hx.le h5

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] in
theorem lt_sum_exponents_of_one_le_valuation (hO : AtI K O) {n : ℕ} (y : Fin n → K) (M : ℕ+) (e : Fin n → ℕ) {g R : Ω}
    (hg : g * algebraMap (RatFunc K) Ω RatFunc.X ∈ O.nonunits)
    (hR : R ^ (M : ℕ) = ∏ d : Fin n, (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y d)) ^ e d)
    (hφ : 1 ≤ O.valuation (g * R)) : (M : ℕ) < ∑ d : Fin n, e d := by
  have hx := one_lt_valuation_X_at_infinity hO
  have hy : ∀ d, O.valuation (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y d)) =
      O.valuation (algebraMap (RatFunc K) Ω RatFunc.X) := fun d =>
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt ((O.valuation_le_one_iff _).2 (hO.1 _)) hx)
  have hRv : O.valuation R ^ (M : ℕ) = O.valuation (algebraMap (RatFunc K) Ω RatFunc.X) ^ (∑ d, e d) := by
    rw [← map_pow, hR, map_prod]
    simp only [map_pow, hy]
    rw [Finset.prod_pow_eq_pow_sum]
  by_contra hS
  push Not at hS
  have h1 : 1 ≤ O.valuation (g * R) ^ (M : ℕ) := one_le_pow₀ hφ
  rw [map_mul, mul_pow, hRv] at h1
  have h2 : O.valuation (algebraMap (RatFunc K) Ω RatFunc.X) ^ (∑ d, e d) ≤
      O.valuation (algebraMap (RatFunc K) Ω RatFunc.X) ^ (M : ℕ) := pow_le_pow_right₀ hx.le hS
  have h3 : O.valuation (g * algebraMap (RatFunc K) Ω RatFunc.X) ^ (M : ℕ) < 1 :=
    pow_lt_one₀ zero_le' ((O.mem_nonunits_iff).1 hg) M.ne_zero
  rw [map_mul, mul_pow] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans h1 (mul_le_mul_right h2 _)) h3)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
