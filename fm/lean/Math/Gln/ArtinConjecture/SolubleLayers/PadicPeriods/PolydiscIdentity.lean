import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries

open Filter Topology IsUltrametricDist

namespace ArtinSoluble.P
open Disc

variable {p : ℕ} [hp : Fact p.Prime] {C σ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [Fintype σ]

theorem Disc.norm_lt_of_pow {t : PadicAlgCl p} {n : ℕ} (h : (t + 1) ^ p ^ n = 1) : ‖t‖ < 1 := by
  have n0 := pow_ne_zero n hp.out.ne_zero
  have h1 : ‖t + 1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, h, norm_one])
  have h2 : ‖t‖ ≤ 1 := by simpa [h1] using norm_add_le_max (t + 1) (-1)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (⟨t, h2⟩ : (NormedField.valuation (K := PadicAlgCl p)).integer) 1 n
  have hr := congrArg Subtype.val hr
  push_cast at hr
  have : t ^ p ^ n = -(p * t * r) := by linear_combination h - hr
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) n0, ← norm_pow, this, norm_neg]
  exact (norm_mul_le_of_le (norm_mul_le_of_le le_rfl h2) (r₂ := 1) r.2).trans_lt (by simpa using norm_p_lt)

theorem Disc.exists_comb (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (c t : Fin N → PadicAlgCl p), 
    (∀ v, (t v + 1) ^ N = 1 ∧ ‖t v‖ < 1) ∧
    ∑ v, c v * t v ^ m = 1 ∧ ∀ k ≠ m, ‖∑ v, c v * t v ^ k‖ ≤ ε := by
  obtain ⟨N, ⟨n, hn⟩, hm, hN⟩ : ∃ N : ℕ, (∃ n, N = p ^ n) ∧ m < N ∧ ∀ j ∈ Finset.range m, ‖(N / (j + 1) : PadicAlgCl p)‖ ≤ ε := by
    obtain ⟨n, h1, h2⟩ := ((eventually_ge_atTop m).and ((eventually_all_finset (.range m)).2 fun j _ =>
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt (p := p))).div_const (j + 1)).norm.eventually_le_const
        (u := ε) (by simpa))).exists
    exact ⟨p ^ n, ⟨n, rfl⟩, h1.trans_lt (Nat.lt_pow_self hp.out.one_lt), by simpa using h2⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hm)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (N + 1)
  obtain ⟨t, ti, ht⟩ : ∃ t : Fin (N + 1) → PadicAlgCl p, Function.Injective t ∧ ∀ v, (t v + 1) ^ (N + 1) = 1 :=
    ⟨fun v => ζ ^ v.1 - 1, fun a b e => Fin.ext (hζ.pow_inj a.2 b.2 (sub_left_injective e)), fun v => by
      rw [sub_add_cancel, pow_right_comm, hζ.pow_eq_one, one_pow]⟩
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.det_vandermonde_ne_zero_iff.2 ti).isUnit) fun k => if k.1 = m then 1 else 0
  have hc (k) (h : k < N + 1) : ∑ v, c v * t v ^ k = if k = m then 1 else 0 := congr_fun hc ⟨k, h⟩
  refine ⟨_, c, t, fun v => ⟨ht v, norm_lt_of_pow (n := n) (by rw [← hn, ht])⟩, by simp [hc m hm], fun k => ?_⟩
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  intro hk
  rcases lt_or_ge k (N + 1) with h | h
  · simp [hc k h, hk, hε.le]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e (v) : c v * t v ^ (N + 1 + k) = -∑ j ∈ .range N, ((N + 1).choose (j + 1) : PadicAlgCl p) * (c v * t v ^ (j + 1 + k)) := by
    have := ht v
    rw [add_pow, Finset.sum_range_succ', Finset.sum_range_succ] at this
    simp at this
    rw [pow_add, eq_neg_of_add_eq_zero_right this, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  simp only [e, Finset.sum_neg_distrib, norm_neg]
  rw [Finset.sum_comm]
  refine norm_sum_le_of_forall_le_of_nonneg hε.le fun j hj => ?_
  rw [← Finset.mul_sum, ← one_mul ε]
  by_cases hj' : j + 1 + k = m
  · rw [hj', hc m hm, if_pos rfl, mul_one]
    refine (congrArg norm ?_).trans_le (norm_mul_le_of_le (norm_natCast_le_one _ (N.choose j)) (hN j (by simp; omega)))
    rw [← mul_div_assoc, eq_div_iff (Nat.cast_add_one_ne_zero j), mul_comm (N.choose j : PadicAlgCl p)]
    exact_mod_cast (Nat.add_one_mul_choose_eq N j).symm
  · exact norm_mul_le_of_le (norm_natCast_le_one _ _) (ih _ (by simp at hj; omega) hj')

theorem Disc.pow_eq_one {χ : Chars p σ} {N : ℕ} (h : ∀ s, (coord χ s + 1) ^ N = 1) : χ ^ N = 1 :=
  (unique_char 0 (by simp)).unique (funext fun s => by simpa [coord, sub_eq_zero] using h s) (funext fun s => by simp [coord])

theorem Disc.eq_zero [CompleteSpace C] {a : MvPowerSeries σ C} (ha : Bdd a) (χ₀ : Chars p σ)
    (h : ∀ ξ, IsOfFinOrder ξ → ev a (χ₀ * ξ) = 0) : a = 0 := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  have ⟨M, hM⟩ := ha
  obtain ⟨b, hM, -, hb⟩ := exists_translate hM χ₀
  suffices b = 0 from MvPowerSeries.ext fun m => norm_le_zero_iff.1
    (norm_coeff_le ha (fun χ => by rw [← mul_inv_cancel_left χ₀ χ, ← hb, this]; simp) m)
  refine MvPowerSeries.ext fun m => by_contra fun hm => ?_
  have hm : 0 < ‖b.coeff m‖ := norm_pos_iff.2 hm
  obtain ⟨ε, hε, hlt⟩ := exists_pos_mul_lt hm M
  choose N c t ht c1 c2 using fun s => exists_comb (p := p) (m s) (lt_min hε one_pos)
  choose χ hχ using fun v : ∀ s, Fin (N s) => (unique_char (fun s => t s (v s)) fun s => (ht s _).2).exists
  have z (v) : ev b (χ v) = 0 := (hb _).trans (h _ (isOfFinOrder_iff_pow_eq_one.2 ⟨∏ s, N s, Finset.prod_pos fun s _ => (v s).pos,
    Disc.pow_eq_one fun s => by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), pow_mul, hχ, (ht _ _).1, one_pow]⟩))
  have H : HasSum (fun k => b.coeff k * algebraMap _ C (∏ s, ∑ v, c s v * t s v ^ k s))
      (∑ v, ev b (χ v) * algebraMap _ C (∏ s, c s (v s))) := by
    refine (hasSum_sum fun v _ => (hasSum_ev ⟨M, hM⟩ (χ v)).mul_right _).congr_fun fun k => ?_
    simp only [Fintype.prod_sum, map_sum, Finset.mul_sum, mon, ← map_pow, ← map_prod, mul_assoc, ← map_mul,
      ← Finset.prod_mul_distrib, hχ, mul_comm (c _ _)]
  have H := norm_hasSum_eq H m
  simp only [c1, Finset.prod_const_one, map_one, mul_one, z, zero_mul, Finset.sum_const_zero, norm_zero] at H
  refine hm.ne (H hm fun k hk => (norm_mul_le_of_le (hM k) ?_).trans_lt hlt)
  obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 hk
  rw [norm_algebraMap', norm_prod]
  refine (prod_le_single (fun _ => norm_nonneg _) (fun s => ?_) s).trans ((c2 s _ hs).trans (min_le_left _ _))
  by_cases e : k s = m s
  exacts [by simp [e, c1], (c2 s _ e).trans (min_le_right _ _)]

end ArtinSoluble.P
