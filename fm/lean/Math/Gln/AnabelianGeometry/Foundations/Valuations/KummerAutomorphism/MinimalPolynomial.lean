import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A]

omit [IsAlgClosed A] in
theorem valuation_zpow_inj_of_lt_one (W : ValuationSubring A) {a : A} (ha0 : a ≠ 0)
    (ha : W.valuation a < 1) {m n : ℤ} (h : W.valuation a ^ m = W.valuation a ^ n) : m = n :=
  (zpow_right_strictAnti₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)) ha).injective h

theorem minpoly_eq_X_pow_sub_C_of_parameter (W : ValuationSubring A) {t : F} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap F A t) < 1)
    (hpar : ∀ x : F, x ≠ 0 → ∃ n : ℤ,
      W.valuation (algebraMap F A x) = W.valuation (algebraMap F A t) ^ n)
    {N : ℕ} (hN : 0 < N) {y : A} (hy : y ^ N = algebraMap F A t) :
    minpoly F y = X ^ N - C t := by
  have hmon : (X ^ N - C t : F[X]).Monic := monic_X_pow_sub_C t hN.ne'
  have hint : IsIntegral F y := ⟨X ^ N - C t, hmon, by simp [eval₂_sub, hy]⟩
  have hdvd : minpoly F y ∣ X ^ N - C t := minpoly.dvd F y (by simp [hy])
  have ht0' : algebraMap F A t ≠ 0 := by simpa using ht0
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hy; exact ht0' hy.symm
  set f := minpoly F y with hf
  have hfm : f.Monic := minpoly.monic hint
  have hdN : f.natDegree ≤ N := by
    have := natDegree_le_of_dvd hdvd hmon.ne_zero
    rwa [natDegree_X_pow_sub_C] at this
  have hd1 : 0 < f.natDegree := minpoly.natDegree_pos hint
  set g := f.map (algebraMap F A) with hg
  have hgs : g.Splits := IsAlgClosed.splits _
  have hgm : g.Monic := hfm.map _
  have hgd : g.natDegree = f.natDegree := natDegree_map _
  have hroots : ∀ r ∈ g.roots, W.valuation r = W.valuation y := by
    intro r hr
    have hr0 : g.IsRoot r := (mem_roots hgm.ne_zero).mp hr
    have hr1 : r ^ N = algebraMap F A t := by
      obtain ⟨q, hq⟩ := hdvd
      have := congrArg (fun P : F[X] => (P.map (algebraMap F A)).eval r) hq
      simp only [Polynomial.map_mul, eval_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
        map_C, eval_sub, eval_pow, eval_X, eval_C] at this
      rw [← hg, hr0.eq_zero, zero_mul, sub_eq_zero] at this
      exact this
    have : W.valuation r ^ N = W.valuation y ^ N := by rw [← map_pow, ← map_pow, hr1, hy]
    exact (pow_left_inj₀ zero_le zero_le hN.ne').mp this
  have hc0 : g.coeff 0 = (-1) ^ g.natDegree * g.roots.prod := hgs.coeff_zero_eq_prod_roots_of_monic hgm
  have hcard : g.roots.card = f.natDegree := by rw [← hgd]; exact hgs.natDegree_eq_card_roots.symm
  have hvc : W.valuation (algebraMap F A (f.coeff 0)) = W.valuation y ^ f.natDegree := by
    rw [← coeff_map, ← hg, hc0, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
      map_multiset_prod, Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.prod_replicate,
      hcard]
  obtain ⟨n, hn⟩ := hpar (f.coeff 0) (minpoly.coeff_zero_ne_zero hint hy0)
  rw [hvc] at hn
  have hz : W.valuation (algebraMap F A t) ^ ((f.natDegree : ℤ)) =
      W.valuation (algebraMap F A t) ^ (n * N) := by
    calc W.valuation (algebraMap F A t) ^ ((f.natDegree : ℤ))
        = (W.valuation y ^ f.natDegree) ^ N := by
          rw [zpow_natCast, ← hy, map_pow, ← pow_mul, ← pow_mul, mul_comm]
      _ = W.valuation (algebraMap F A t) ^ (n * N) := by
          rw [hn, ← zpow_natCast, ← zpow_mul]
  have he := valuation_zpow_inj_of_lt_one W ht0' hvt hz
  have hdeq : f.natDegree = N := by
    have h1 : (0 : ℤ) < f.natDegree := by exact_mod_cast hd1
    have h2 : (f.natDegree : ℤ) ≤ N := by exact_mod_cast hdN
    have h3 : (0 : ℤ) < N := by exact_mod_cast hN
    have hn1 : n = 1 := by
      rcases lt_trichotomy n 1 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [hn1, one_mul] at he
    exact_mod_cast he
  exact (eq_of_monic_of_dvd_of_natDegree_le hfm hmon hdvd
    (by rw [natDegree_X_pow_sub_C, hdeq])).symm

end G
end PadicSections
