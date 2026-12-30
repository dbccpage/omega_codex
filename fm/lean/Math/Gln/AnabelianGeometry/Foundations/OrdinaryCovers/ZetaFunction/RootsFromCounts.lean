import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.ZetaFunction.CoefficientLemmas

namespace PadicSections
namespace Z
open PowerSeries AbsoluteGrothendieck.ClassGroupPTorsion

private theorem exists_integral_roots_zeta_function {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (q : ℕ) (hq : 2 ≤ q)
    (g : ℕ) (a : ℕ → ℕ → ℕ) (S : ℕ → K) (h : ℕ → K)
    (hrec : ∀ r : ℕ, 1 ≤ r → (a r 0 : K) = 1 ∧
      ∀ n : ℕ, (n : K) * (a r n : K) = ∑ m ∈ Finset.Icc 1 n, S (r * m) * (a r (n - m) : K))
    (hcls : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 2 * g ≤ n + 1 →
      (a r n : K) * ((q : K) ^ r - 1) = h r * (((q : K) ^ r) ^ (n + 1 - g) - 1))
    (hK : 1 ≤ g → (a 1 (2 * g - 2) : K) * ((q : K) ^ 1 - 1) =
      h 1 * (((q : K) ^ 1) ^ (g - 1) - 1) + ((q : K) ^ 1) ^ g - ((q : K) ^ 1) ^ (g - 1)) :
    ∃ s : Multiset K, s.card = 2 * g ∧ (∀ b ∈ s, IsIntegral ℤ b) ∧ s.prod = (q : K) ^ g ∧
      ∀ r : ℕ, 1 ≤ r → h r = (s.map fun b => 1 - b ^ r).prod := by
  have hQ : ∀ r : ℕ, 1 ≤ r → (q : K) ^ r ≠ 1 := fun r hr e => by
    have : q ^ r = 1 := by exact_mod_cast e
    have := Nat.one_lt_pow (n := r) (a := q) (by omega) hq
    omega
  have hR := fun r hr => isLogDerivativeSeries_of_recurrence (fun n => (a r n : K)) _ (hrec r hr).1 (hrec r hr).2
  have hB := fun r hr => coeff_mul_one_sub_C_mul_X_eq_of_le _ (hQ r hr) g _ (fun n => (a r n : K)) (hcls r hr)
  obtain ⟨s, hs, e⟩ := exists_mk_eq_prod_one_sub_C_mul_X (fun n => coeff n (mk (fun n => (a 1 n : K)) * (1 - C ((q : K) ^ 1) * X) *
      (1 - C 1 * X))) (2 * g)
    (by simp [(hrec 1 le_rfl).1]) fun n hn => by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [coeff_succ_mul_one_sub_C_mul_X, hB 1 le_rfl _ (by omega), hB 1 le_rfl _ (by omega), mul_one, sub_self]
  have e1 : mk (fun n => (a 1 n : K)) * (1 - C ((q : K) ^ 1) * X) * (1 - C 1 * X) =
      (s.map fun b => 1 - C b * X).prod := by
    rw [← e]; ext n; rw [coeff_mk]
  have cK := coeff_two_mul_genus_zeta_numerator ((q : K) ^ 1) (hQ 1 le_rfl) g (h 1) (fun n => (a 1 n : K))
    (hrec 1 le_rfl).1 (hcls 1 le_rfl) hK
  rw [e1] at cK
  have hq0 : ((q : K) ^ 1) ^ g ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega)))
  have hcard : s.card = 2 * g := by
    by_contra hne
    exact hq0 (cK ▸ coeff_prod_one_sub_C_mul_X_eq_zero s (2 * g) (by omega))
  have hprod : s.prod = (q : K) ^ g := by
    have h1 := coeff_card_prod_linear_factors s
    rw [← P_coe] at cK
    rw [Polynomial.coeff_coe, ← hcard, h1, Multiset.prod_map_neg, hcard, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one] at cK
    exact cK
  set Pz : PowerSeries ℤ := mk (fun n => (a 1 n : ℤ)) * (1 - C (q : ℤ) * X) * (1 - C 1 * X) with hPz
  have hmap : PowerSeries.map (Int.castRingHom K) Pz =
      mk (fun n => (a 1 n : K)) * (1 - C ((q : K) ^ 1) * X) * (1 - C 1 * X) := by
    rw [hPz, map_mul, map_mul, map_sub, map_sub, map_one, map_mul, map_mul, PowerSeries.map_C,
      PowerSeries.map_C, PowerSeries.map_X, pow_one, map_one, map_natCast]
    congr 2
    ext n; simp
  have hf : (PowerSeries.trunc (2 * g + 1) Pz).map (Int.castRingHom K) = linearFactorProduct s := by
    ext n
    rw [Polynomial.coeff_map, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rw [← PowerSeries.coeff_map, hmap, e1, ← P_coe, Polynomial.coeff_coe]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_linearFactorProduct_le s).trans_lt (by omega)), map_zero]
  have hf0 : (PowerSeries.trunc (2 * g + 1) Pz).coeff 0 = 1 := by
    have ha0 : a 1 0 = 1 := by exact_mod_cast (hrec 1 le_rfl).1
    rw [PowerSeries.coeff_trunc, if_pos (by omega), hPz]
    simp [ha0]
  have hint : ∀ b ∈ s, IsIntegral ℤ b := fun b hb => by
    have hb0 : b ≠ 0 := fun e0 => by
      rw [e0] at hb
      exact hq0 (by rw [pow_one, ← hprod]; exact Multiset.prod_eq_zero hb)
    refine isIntegral_of_eval_inv_eq_zero _ hf0 b hb0 ?_
    rw [← Polynomial.eval_map, hf, P_eval]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, by rw [mul_inv_cancel₀ hb0, sub_self]⟩)
  have e2 : mk (fun n => (a 1 n : K)) = (s.map fun b => 1 - C b * X).prod * (mk fun n => ((q : K) ^ 1) ^ n) *
      (mk fun n => (1 : K) ^ n) := by
    rw [← e1]
    linear_combination (-mk (fun n => (a 1 n : K))) * geometric_mul_one_sub_C_mul_X ((q : K) ^ 1) -
      mk (fun n => (a 1 n : K)) * (1 - C ((q : K) ^ 1) * X) * (mk fun n => ((q : K) ^ 1) ^ n) *
        geometric_mul_one_sub_C_mul_X (1 : K)
  have h1 := hR 1 le_rfl
  rw [e2] at h1
  have hS := eq_of_seriesWithoutConstantTerm_eq (isLogDerivativeSeries_unique_right h1 (isLogDerivativeSeries_prod_mul_geometric s _))
  refine ⟨s, hcard, hint, hprod, fun r hr => ?_⟩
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
  have e4 : mk (fun n => (a r n : K)) * (1 - C ((q : K) ^ r) * X) * (1 - C 1 * X) =
      ((s.map fun b => b ^ r).map fun b => 1 - C b * X).prod := by
    rw [e3]
    linear_combination ((s.map fun b => b ^ r).map fun b => 1 - C b * X).prod * geometric_mul_one_sub_C_mul_X ((q : K) ^ r) +
      ((s.map fun b => b ^ r).map fun b => 1 - C b * X).prod * (1 - C ((q : K) ^ r) * X) *
      (mk fun n => ((q : K) ^ r) ^ n) * geometric_mul_one_sub_C_mul_X (1 : K)
  have h5 := sum_coeff_prod_one_sub_C_mul_X (s.map fun b => b ^ r) (2 * g) (by rw [Multiset.card_map, hcard])
  rw [← e4, sum_coeff_mul_one_sub_X, hB r hr _ le_rfl, Multiset.map_map] at h5
  exact h5

end Z
end PadicSections

namespace PadicSections
namespace Z

theorem zetaRootsFromDivisorCounts_holds : PadicSections.K.ZetaRootsFromDivisorCounts := by
  intro l _ Q g a S h hQ hrec hcls hK
  refine exists_integral_roots_zeta_function (K := PadicAlgCl l) Q hQ g a (fun k => (S k : PadicAlgCl l))
    (fun r => (h r : PadicAlgCl l)) ?_ ?_ ?_
  · intro r hr
    refine ⟨by exact_mod_cast (hrec r hr).1, fun n => ?_⟩
    have := congrArg (Int.cast : ℤ → PadicAlgCl l) ((hrec r hr).2 n)
    push_cast at this
    exact this
  · intro r hr n hn
    have := congrArg (Int.cast : ℤ → PadicAlgCl l) (hcls r hr n hn)
    push_cast at this
    exact this
  · intro hg
    have := congrArg (Int.cast : ℤ → PadicAlgCl l) (hK hg 1 le_rfl)
    push_cast at this
    simpa only [one_mul, pow_one] using this

end Z
end PadicSections
