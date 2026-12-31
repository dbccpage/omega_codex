import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.LinearFactors

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open PowerSeries
noncomputable section
variable {K : Type} [Field K]

theorem coeff_succ_mul_one_sub_C_mul_X (A : PowerSeries K) (c : K) (n : ℕ) :
    coeff (n + 1) (A * (1 - C c * X)) = coeff (n + 1) A - coeff n A * c := by
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C]

theorem sum_coeff_mul_one_sub_X (B : PowerSeries K) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), coeff n (B * (1 - C 1 * X)) = coeff M B := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, coeff_succ_mul_one_sub_C_mul_X]; ring

theorem coeff_mul_one_sub_C_mul_X_eq_of_le (Q : K) (hQ : Q ≠ 1) (g : ℕ) (hh : K) (a : ℕ → K)
    (hcls : ∀ n : ℕ, 2 * g ≤ n + 1 → a n * (Q - 1) = hh * (Q ^ (n + 1 - g) - 1)) (n : ℕ) (hn : 2 * g ≤ n) :
    coeff n (mk a * (1 - C Q * X)) = hh := by
  refine mul_right_cancel₀ (sub_ne_zero.2 hQ) ?_
  cases n with
  | zero =>
    obtain rfl : g = 0 := by omega
    simpa using hcls 0 (by omega)
  | succ n =>
    have h1 := hcls n hn
    have h2 := hcls (n + 1) (by omega)
    rw [show n + 1 + 1 - g = n + 1 - g + 1 by omega, pow_succ] at h2
    rw [coeff_succ_mul_one_sub_C_mul_X, coeff_mk, coeff_mk]
    linear_combination h2 - Q * h1

theorem isLogDerivativeSeries_prod_mul_geometric (s : Multiset K) (Q : K) :
    IsLogDerivativeSeries ((s.map fun b => 1 - C b * X).prod * (mk fun n => Q ^ n) * (mk fun n => (1 : K) ^ n))
      (seriesWithoutConstantTerm fun m => -(s.map fun b => b ^ m).sum + Q ^ m + 1 ^ m) := by
  have h := isLogDerivativeSeries_mul (isLogDerivativeSeries_mul (isLogDerivativeSeries_prod s) (isLogDerivativeSeries_geometric Q)) (isLogDerivativeSeries_geometric 1)
  rw [seriesWithoutConstantTerm_add, seriesWithoutConstantTerm_add] at h
  exact h

theorem exists_eq_prod_one_sub_pow_card_le [CharZero K] [IsAlgClosed K] (q : ℕ) (hq : 2 ≤ q) (g : ℕ) (a : ℕ → ℕ → K) (S : ℕ → K) (h : ℕ → K)
    (hrec : ∀ r : ℕ, 1 ≤ r → a r 0 = 1 ∧
      ∀ n : ℕ, (n : K) * a r n = ∑ m ∈ Finset.Icc 1 n, S (r * m) * a r (n - m))
    (hcls : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 2 * g ≤ n + 1 →
      a r n * ((q : K) ^ r - 1) = h r * (((q : K) ^ r) ^ (n + 1 - g) - 1)) :
    ∃ s : Multiset K, s.card ≤ 2 * g ∧ ∀ r : ℕ, 1 ≤ r → h r = (s.map fun b => 1 - b ^ r).prod := by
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
  refine ⟨s, hs, fun r hr => ?_⟩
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

end
end AbsoluteGrothendieck.ClassGroupPTorsion
