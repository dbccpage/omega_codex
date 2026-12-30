import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.ZetaNumerator

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ClassGroupPTorsion PowerSeries
noncomputable section
variable {K : Type} [Field K]

theorem zeta_zeta [CharZero K] [IsAlgClosed K] (q : ℕ) (hq : 2 ≤ q) (g : ℕ) (a : ℕ → ℕ → K) (S : ℕ → K) (h : ℕ → K)
    (hrec : ∀ r : ℕ, 1 ≤ r → a r 0 = 1 ∧
      ∀ n : ℕ, (n : K) * a r n = ∑ m ∈ Finset.Icc 1 n, S (r * m) * a r (n - m))
    (hcls : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 2 * g ≤ n + 1 →
      a r n * ((q : K) ^ r - 1) = h r * (((q : K) ^ r) ^ (n + 1 - g) - 1)) :
    ∃ s : Multiset K, s.card ≤ 2 * g ∧
      mk (a 1) * (1 - C ((q : K) ^ 1) * X) * (1 - C 1 * X) = (s.map fun b => 1 - C b * X).prod ∧
      ∀ r : ℕ, 1 ≤ r → h r = (s.map fun b => 1 - b ^ r).prod := by
  have hQ : ∀ r : ℕ, 1 ≤ r → (q : K) ^ r ≠ 1 := fun r hr e => by
    have : q ^ r = 1 := by exact_mod_cast e
    have := Nat.one_lt_pow (n := r) (a := q) (by omega) hq
    omega
  have hR := fun r hr => isLogDerivativeSeries_of_recurrence _ _ (hrec r hr).1 (hrec r hr).2
  have hB := fun r hr => coeff_mul_one_sub_C_mul_X_eq_of_le _ (hQ r hr) g _ _ (hcls r hr)
  obtain ⟨s, hs, e⟩ := exists_mk_eq_prod_one_sub_C_mul_X (fun n => coeff n (mk (a 1) * (1 - C ((q : K) ^ 1) * X) * (1 - C 1 * X))) (2 * g)
    (by simp [(hrec 1 le_rfl).1]) fun n hn => by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [coeff_succ_mul_one_sub_C_mul_X, hB 1 le_rfl _ (by omega), hB 1 le_rfl _ (by omega), mul_one, sub_self]
  have e1 : mk (a 1) * (1 - C ((q : K) ^ 1) * X) * (1 - C 1 * X) = (s.map fun b => 1 - C b * X).prod := by
    rw [← e]; ext n; rw [coeff_mk]
  have e2 : mk (a 1) = (s.map fun b => 1 - C b * X).prod * (mk fun n => ((q : K) ^ 1) ^ n) *
      (mk fun n => (1 : K) ^ n) := by
    rw [← e1]
    linear_combination (-mk (a 1)) * geometric_mul_one_sub_C_mul_X ((q : K) ^ 1) -
      mk (a 1) * (1 - C ((q : K) ^ 1) * X) * (mk fun n => ((q : K) ^ 1) ^ n) * geometric_mul_one_sub_C_mul_X (1 : K)
  have h1 := hR 1 le_rfl
  rw [e2] at h1
  have hS := eq_of_seriesWithoutConstantTerm_eq (isLogDerivativeSeries_unique_right h1 (isLogDerivativeSeries_prod_mul_geometric s _))
  refine ⟨s, hs, e1, fun r hr => ?_⟩
  have h3 := isLogDerivativeSeries_prod_mul_geometric (s.map fun b => b ^ r) ((q : K) ^ r)
  have h4 : (seriesWithoutConstantTerm fun m => S (r * m)) =
      seriesWithoutConstantTerm fun m => -((s.map fun b => b ^ r).map fun b => b ^ m).sum + ((q : K) ^ r) ^ m + 1 ^ m := by
    ext m
    rw [seriesWithoutConstantTerm, seriesWithoutConstantTerm, coeff_mk, coeff_mk]
    split_ifs with hm
    · rfl
    · have := hS (r * m) (Nat.mul_pos hr (by omega))
      simp only [one_mul, pow_one, one_pow] at this
      simp [this, pow_mul]
  rw [← h4] at h3
  have e3 := isLogDerivativeSeries_unique_left (hR r hr) h3
  have e4 : mk (a r) * (1 - C ((q : K) ^ r) * X) * (1 - C 1 * X) =
      ((s.map fun b => b ^ r).map fun b => 1 - C b * X).prod := by
    rw [e3]
    linear_combination ((s.map fun b => b ^ r).map fun b => 1 - C b * X).prod * geometric_mul_one_sub_C_mul_X ((q : K) ^ r) +
      ((s.map fun b => b ^ r).map fun b => 1 - C b * X).prod * (1 - C ((q : K) ^ r) * X) *
      (mk fun n => ((q : K) ^ r) ^ n) * geometric_mul_one_sub_C_mul_X (1 : K)
  have h5 := sum_coeff_prod_one_sub_C_mul_X (s.map fun b => b ^ r) (2 * g) (by rwa [Multiset.card_map])
  rw [← e4, sum_coeff_mul_one_sub_X, hB r hr _ le_rfl, Multiset.map_map] at h5
  exact h5

theorem coeff_card_prod_one_sub_C_mul_X (s : Multiset K) : coeff s.card (s.map fun b => 1 - C b * X).prod = (-1) ^ s.card * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm, coeff_succ_mul_one_sub_C_mul_X, ih,
      coeff_prod_one_sub_C_mul_X_eq_zero s _ (Nat.lt_succ_self _), Multiset.prod_cons]
    ring

theorem isIntegral_of_map_eq_prod_one_sub_C_mul_X (s : Multiset K) (Z : PowerSeries ℤ) (h0 : coeff 0 Z = 1)
    (hZ : map (Int.castRingHom K) Z = (s.map fun b => 1 - C b * X).prod) (b : K) (hb : b ∈ s) :
    IsIntegral ℤ b := by
  by_cases hb0 : b = 0
  · rw [hb0]; exact isIntegral_zero
  have hc : ∀ n : ℕ, (linearFactorProduct s).coeff n = ((coeff n Z : ℤ) : K) := fun n => by
    rw [← Polynomial.coeff_coe, P_coe, ← hZ, coeff_map]; rfl
  have he := P_eval s b⁻¹
  rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, by rw [mul_inv_cancel₀ hb0, sub_self]⟩),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_linearFactorProduct_le s)), Finset.sum_range_succ'] at he
  refine ⟨Polynomial.X ^ s.card + ∑ n ∈ Finset.range s.card,
    Polynomial.C (coeff (n + 1) Z) * Polynomial.X ^ (s.card - (n + 1)), Polynomial.monic_X_pow_add ?_, ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun n hn => ?_)
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    have := Finset.mem_range.1 hn
    exact_mod_cast (show s.card - (n + 1) < s.card by omega)
  · have h1 : ∑ n ∈ Finset.range s.card, ((coeff (n + 1) Z : ℤ) : K) * b ^ (s.card - (n + 1)) =
        b ^ s.card * ∑ n ∈ Finset.range s.card, (linearFactorProduct s).coeff (n + 1) * b⁻¹ ^ (n + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hc, pow_sub₀ _ hb0 (show n + 1 ≤ s.card from Finset.mem_range.1 hn), inv_pow]; ring
    rw [hc 0, h0] at he
    rw [← Polynomial.aeval_def]
    simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    rw [h1]
    push_cast at he
    linear_combination b ^ s.card * he

end
end AbsoluteGrothendieck.PicTorsionPairing
