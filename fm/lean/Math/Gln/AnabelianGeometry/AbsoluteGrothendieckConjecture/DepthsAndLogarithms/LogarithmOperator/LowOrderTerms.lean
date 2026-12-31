import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
namespace AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
open MvPowerSeries
noncomputable section

variable {R : Type*} [CommRing R] {h : ℕ}

def lo_w (n : ℕ) (i : Fin h) : MvPowerSeries (Fin h) R :=
  ∑ k ∈ Finset.range n, (1 + X i) ^ k

theorem lo_a_eq (n : ℕ) (i : Fin h) :
    (1 + X i : MvPowerSeries (Fin h) R) ^ n - 1 = lo_w n i * X i := by
  have := geom_sum_mul (1 + X i : MvPowerSeries (Fin h) R) n
  rw [add_sub_cancel_left] at this
  rw [lo_w, this]

theorem lo_const_w (n : ℕ) (i : Fin h) : constantCoeff (lo_w (R := R) n i) = n := by
  simp [lo_w]

theorem lo_prod_eq (n : ℕ) (d : Fin h →₀ ℕ) :
    (d.prod fun s e => ((1 + X s : MvPowerSeries (Fin h) R) ^ n - 1) ^ e) =
      (∏ i, lo_w n i ^ d i) * monomial d 1 := by
  simp only [lo_a_eq, monomial_one_eq, Finsupp.prod_pow, mul_pow]
  rw [Finsupp.prod_fintype _ _ (by simp), Finset.prod_mul_distrib]

theorem lo_coeff_prod (n : ℕ) (d e : Fin h →₀ ℕ) (he : e.degree ≤ d.degree) :
    coeff e (d.prod fun s k => ((1 + X s : MvPowerSeries (Fin h) R) ^ n - 1) ^ k) =
      if e = d then (n : R) ^ d.degree else 0 := by
  rw [lo_prod_eq, coeff_mul_monomial]
  by_cases hde : d ≤ e
  · have hed : e = d := by
      have h1 : e - d + d = e := tsub_add_cancel_of_le hde
      have h2 : (e - d).degree + d.degree = e.degree := by rw [← map_add, h1]
      have h3 : (e - d).degree = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h3
      rw [← h1, h3, zero_add]
    subst hed
    rw [if_pos le_rfl, if_pos rfl, tsub_self, coeff_zero_eq_constantCoeff_apply, map_prod]
    simp only [map_pow, lo_const_w, mul_one]
    rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  · rw [if_neg hde, if_neg]
    rintro rfl
    exact hde le_rfl

variable (p : ℕ) [Fact p.Prime]

theorem lo_frob (j : ℕ) (u : MvPowerSeries (Fin h) ℚ_[p]) (hu : (j : ℕ∞) ≤ u.order) :
    ((j + 1 : ℕ) : ℕ∞) ≤ (frob p u - (p : ℚ_[p]) ^ j • u).order := by
  have ha : HasSubst (fun i : Fin h => (1 + X i : MvPowerSeries (Fin h) ℚ_[p]) ^ p - 1) :=
    hasSubst_of_constantCoeff_zero (fun i => by simp)
  refine le_order fun e he => ?_
  have he' : e.degree ≤ j := by
    have := ENat.natCast_lt_natCast.mp he
    omega
  rw [map_sub, coeff_smul, frob, coeff_subst ha, finsum_eq_single _ e]
  · rw [lo_coeff_prod p e e le_rfl, if_pos rfl, smul_eq_mul]
    by_cases hj : e.degree < j
    · rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hj) hu)]
      simp
    · have : e.degree = j := by omega
      rw [this]
      ring
  · intro d hd
    by_cases hdj : d.degree < j
    · rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hdj) hu), zero_smul]
    · rw [lo_coeff_prod p d e (by omega), if_neg (fun h => hd h.symm), smul_zero]

theorem succ_le_order_flog_one_add_sub (j : ℕ) (hj : 1 ≤ j) (u : MvPowerSeries (Fin h) ℚ_[p]) (hu : (j : ℕ∞) ≤ u.order) :
    ((j + 1 : ℕ) : ℕ∞) ≤ (formalLogarithm p (1 + u) - u).order := by
  have h0 : constantCoeff u = 0 :=
    one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by exact_mod_cast hj) hu)
  have ha : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero h0
  refine le_order fun e he => ?_
  have he' : e.degree ≤ j := by
    have := ENat.natCast_lt_natCast.mp he
    omega
  rw [map_sub, formalLogarithm, add_sub_cancel_left, PowerSeries.coeff_subst ha, finsum_eq_single _ 1]
  · simp
  · intro k hk
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · have h1 : (((k + 2) * j : ℕ) : ℕ∞) ≤ (u ^ (k + 2)).order := by
        refine le_trans ?_ (le_order_pow _)
        rw [nsmul_eq_mul, Nat.cast_mul]
        gcongr
      have h2 : e.degree < (k + 2) * j := by nlinarith
      rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h2) h1), smul_zero]

theorem lo_main : FormalLogarithmLowestTerm p := fun _ j u hj hu => ⟨succ_le_order_flog_one_add_sub p j hj u hu, lo_frob p j u hu⟩

end
end AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
