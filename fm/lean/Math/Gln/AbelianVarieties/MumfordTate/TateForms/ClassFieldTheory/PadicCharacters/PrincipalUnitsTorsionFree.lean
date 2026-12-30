import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PlacesAndInertia

namespace MumfordTateTateForms

open Polynomial

theorem padicAlgCl_norm_intCast_le_one {q : ℕ} [Fact q.Prime] (a : ℤ) : ‖(a : PadicAlgCl q)‖ ≤ 1 := by
  have h := PadicAlgCl.norm_extends (p := q) (a : ℚ_[q])
  have h2 : ((a : ℚ_[q]) : PadicAlgCl q) = (a : PadicAlgCl q) := by simp
  rw [h2] at h
  rw [h]; exact Padic.norm_int_le_one a

theorem padicAlgCl_norm_le_one_of_isIntegral {q : ℕ} [Fact q.Prime] {y : PadicAlgCl q}
    (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hy
  by_contra hlt
  push_neg at hlt
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by simpa using hm.coeff_natDegree
    simp [hc] at hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at hf
  have hne : (Finset.range f.natDegree).Nonempty := Finset.nonempty_range_iff.2 hn
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun i => algebraMap ℤ (PadicAlgCl q) (f.coeff i) * y ^ i)
  have key : ‖y ^ f.natDegree‖ ≤ ‖algebraMap ℤ (PadicAlgCl q) (f.coeff i) * y ^ i‖ := by
    rw [← norm_neg, ← hf]; exact hle
  rw [norm_mul, norm_pow, norm_pow] at key
  have hc : ‖algebraMap ℤ (PadicAlgCl q) (f.coeff i)‖ ≤ 1 := by
    simpa using padicAlgCl_norm_intCast_le_one (q := q) (f.coeff i)
  have h3 : ‖y‖ ^ f.natDegree ≤ ‖y‖ ^ i :=
    key.trans (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hc)
  exact absurd h3 (not_le.2 (pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)))

theorem padicInt_norm_pow_sub_one_le₄ {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) (n : ℕ) :
    ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem padicInt_norm_pow_sub_one_of_not_dvd₃ {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} (hu : ‖u - 1‖ < 1)
    {m : ℕ} (hm : ¬ p ∣ m) : ‖u ^ m - 1‖ = ‖u - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  suffices h : ‖∑ i ∈ Finset.range m, u ^ i‖ = 1 by rw [h, one_mul]
  have hm1 : ‖(m : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hm)
  have hpos : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hd : ‖∑ i ∈ Finset.range m, u ^ i - m‖ < 1 := by
    have e : ∑ i ∈ Finset.range m, u ^ i - m = ∑ i ∈ Finset.range m, (u ^ i - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [e]
    obtain ⟨i, _, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 hpos) (fun i => u ^ i - 1)
    exact hle.trans_lt ((padicInt_norm_pow_sub_one_le₄ u i).trans_lt hu)
  have e2 : ∑ i ∈ Finset.range m, u ^ i = (m : ℤ_[p]) + (∑ i ∈ Finset.range m, u ^ i - m) := by ring
  rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hm1]; exact hd.ne'), hm1]
  exact max_eq_left hd.le

theorem padicInt_norm_le_inv_prime_of_lt_one₂ {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : ‖x‖ < 1) :
    ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).1 hx
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)

theorem padicInt_pow_prime_sub_one_eq_add_remainder {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) {u : ℤ_[p]}
    (hu : ‖u - 1‖ < 1) : ∃ R : ℤ_[p], u ^ p - 1 = (p : ℤ_[p]) * (u - 1) + R ∧
      ‖R‖ ≤ ‖u - 1‖ ^ 2 * (p : ℝ)⁻¹ := by
  set x := u - 1 with hx
  have hxp : ‖x‖ ≤ (p : ℝ)⁻¹ := padicInt_norm_le_inv_prime_of_lt_one₂ hu
  have hpn : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv : 0 < (p : ℝ)⁻¹ := by positivity
  have hu' : u = x + 1 := by rw [hx]; ring
  set T : ℕ → ℤ_[p] := fun i => if i < 2 then 0 else x ^ i * (p.choose i : ℤ_[p]) with hT
  have hsum : u ^ p - 1 = (p : ℤ_[p]) * x + ∑ i ∈ Finset.range (p + 1), T i := by
    have h1 : u ^ p = ∑ i ∈ Finset.range (p + 1), x ^ i * (p.choose i : ℤ_[p]) := by
      rw [hu', add_pow]; simp
    have h2 : ∑ i ∈ Finset.range (p + 1), x ^ i * (p.choose i : ℤ_[p])
        = 1 + (p : ℤ_[p]) * x + ∑ i ∈ Finset.range (p + 1), T i := by
      have hp2' : 2 ≤ p + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hp2', ← Finset.sum_range_add_sum_Ico T hp2']
      have e1 : ∑ i ∈ Finset.range 2, T i = 0 := by simp [hT, Finset.sum_range_succ]
      have e2 : ∑ i ∈ Finset.Ico 2 (p + 1), x ^ i * (p.choose i : ℤ_[p])
          = ∑ i ∈ Finset.Ico 2 (p + 1), T i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have : ¬ i < 2 := by
          have := (Finset.mem_Ico.1 hi).1
          omega
        rw [hT]
        exact (if_neg this).symm
      rw [e1, e2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp; ring
    rw [h1, h2]; ring
  have hTle : ∀ i ∈ Finset.range (p + 1), ‖T i‖ ≤ ‖x‖ ^ 2 * (p : ℝ)⁻¹ := by
    intro i hi
    have hi' : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases h2 : i < 2
    · simp only [hT, h2, if_true, norm_zero]; positivity
    · simp only [hT, h2, if_false, norm_mul, norm_pow]
      push_neg at h2
      rcases hi'.lt_or_eq with hlt | heq
      · have hd : (p : ℤ_[p]) ∣ (p.choose i : ℤ_[p]) := by
          exact_mod_cast Nat.cast_dvd_cast (hp.out.dvd_choose_self (by omega) hlt)
        obtain ⟨w, hw⟩ := hd
        rw [hw, norm_mul, hpn]
        have hw1 := PadicInt.norm_le_one w
        have : ‖x‖ ^ i ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) h2
        calc ‖x‖ ^ i * ((p : ℝ)⁻¹ * ‖w‖) ≤ ‖x‖ ^ 2 * ((p : ℝ)⁻¹ * 1) := by
              apply mul_le_mul this (mul_le_mul_of_nonneg_left hw1 hpinv.le) (by positivity)
                (by positivity)
          _ = _ := by ring
      · rw [heq, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
        have h3 : ‖x‖ ^ p ≤ ‖x‖ ^ 3 :=
          pow_le_pow_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) (by omega)
        calc ‖x‖ ^ p ≤ ‖x‖ ^ 3 := h3
          _ = ‖x‖ ^ 2 * ‖x‖ := by ring
          _ ≤ ‖x‖ ^ 2 * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hxp (by positivity)
  have hR : ‖∑ i ∈ Finset.range (p + 1), T i‖ ≤ ‖x‖ ^ 2 * (p : ℝ)⁻¹ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hTle
  exact ⟨_, hsum, hR⟩

theorem padicInt_norm_pow_prime_sub_one_le_of_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) {u : ℤ_[p]}
    (hu : ‖u - 1‖ < 1) : ‖u ^ p - 1‖ ≤ (p : ℝ)⁻¹ * ‖u - 1‖ := by
  obtain ⟨R, hR, hRle⟩ := padicInt_pow_prime_sub_one_eq_add_remainder hp2 hu
  have hpinv : 0 < (p : ℝ)⁻¹ := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have hx0 := norm_nonneg (u - 1)
  rw [hR]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, PadicInt.norm_p]
  · calc ‖R‖ ≤ ‖u - 1‖ ^ 2 * (p : ℝ)⁻¹ := hRle
      _ ≤ (p : ℝ)⁻¹ * ‖u - 1‖ := by nlinarith [mul_nonneg hx0 hpinv.le]

theorem padicInt_norm_pow_prime_pow_sub_one_le {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) {u : ℤ_[p]}
    (hu : ‖u - 1‖ < 1) (n : ℕ) : ‖u ^ (p ^ n) - 1‖ ≤ ((p : ℝ)⁻¹) ^ n * ‖u - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ‖u ^ (p ^ n) - 1‖ < 1 := (padicInt_norm_pow_sub_one_le₄ u _).trans_lt hu
    rw [pow_succ, pow_mul]
    calc ‖(u ^ p ^ n) ^ p - 1‖ ≤ (p : ℝ)⁻¹ * ‖u ^ (p ^ n) - 1‖ := padicInt_norm_pow_prime_sub_one_le_of_odd hp2 h1
      _ ≤ (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ n * ‖u - 1‖) := by
          apply mul_le_mul_of_nonneg_left ih
          positivity
      _ = ((p : ℝ)⁻¹) ^ (n + 1) * ‖u - 1‖ := by ring

theorem toZModPow_pow_prime_pow_eq_one_of_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) {u : ℤ_[p]}
    (hu : ‖u - 1‖ < 1) (ν : ℕ) : PadicInt.toZModPow ν (u ^ (p ^ ν)) = 1 := by
  have h1 : ‖u ^ (p ^ ν) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
    calc ‖u ^ (p ^ ν) - 1‖ ≤ ((p : ℝ)⁻¹) ^ ν * ‖u - 1‖ := padicInt_norm_pow_prime_pow_sub_one_le hp2 hu ν
      _ ≤ ((p : ℝ)⁻¹) ^ ν * 1 := by
          apply mul_le_mul_of_nonneg_left hu.le
          positivity
      _ = (p : ℝ) ^ (-(ν : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_one, sub_eq_zero] at h1
  exact h1

theorem norm_sub_one_lt_one_of_toZModPow_one {p : ℕ} [Fact p.Prime] (u : ℤ_[p])
    (h : PadicInt.toZModPow 1 u = 1) : ‖u - 1‖ < 1 := by
  have : u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, h, sub_self]
  rw [pow_one, Ideal.mem_span_singleton] at this
  exact (PadicInt.norm_lt_one_iff_dvd _).2 this

theorem padicAlgCl_norm_natCast₂ {q : ℕ} [Fact q.Prime] (n : ℕ) :
    ‖(n : PadicAlgCl q)‖ = ‖(n : ℚ_[q])‖ := by
  have h := PadicAlgCl.norm_extends (p := q) (n : ℚ_[q])
  have h2 : ((n : ℚ_[q]) : PadicAlgCl q) = (n : PadicAlgCl q) := by simp
  rw [h2] at h
  exact h

theorem principalUnit_pow_prime_ne_one {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) {u : ℤ_[p]}
    (hu : ‖u - 1‖ < 1) (hne : u ≠ 1) : u ^ p ≠ 1 := by
  set x := u - 1 with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 hne
  have hxp : ‖x‖ ≤ (p : ℝ)⁻¹ := padicInt_norm_le_inv_prime_of_lt_one₂ hu
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hpn : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv : 0 < (p : ℝ)⁻¹ := by positivity
  have hu' : u = x + 1 := by rw [hx]; ring
  set T : ℕ → ℤ_[p] := fun i => if i < 2 then 0 else x ^ i * (p.choose i : ℤ_[p]) with hT
  have hsum : u ^ p - 1 = (p : ℤ_[p]) * x + ∑ i ∈ Finset.range (p + 1), T i := by
    have h1 : u ^ p = ∑ i ∈ Finset.range (p + 1), x ^ i * (p.choose i : ℤ_[p]) := by
      rw [hu', add_pow]; simp
    have h2 : ∑ i ∈ Finset.range (p + 1), x ^ i * (p.choose i : ℤ_[p])
        = 1 + (p : ℤ_[p]) * x + ∑ i ∈ Finset.range (p + 1), T i := by
      have hp2' : 2 ≤ p + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hp2', ← Finset.sum_range_add_sum_Ico T hp2']
      have e1 : ∑ i ∈ Finset.range 2, T i = 0 := by simp [hT, Finset.sum_range_succ]
      have e2 : ∑ i ∈ Finset.Ico 2 (p + 1), x ^ i * (p.choose i : ℤ_[p])
          = ∑ i ∈ Finset.Ico 2 (p + 1), T i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have : ¬ i < 2 := by
          have := (Finset.mem_Ico.1 hi).1
          omega
        rw [hT]
        exact (if_neg this).symm
      rw [e1, e2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp; ring
    rw [h1, h2]; ring
  have hTle : ∀ i ∈ Finset.range (p + 1), ‖T i‖ ≤ ‖x‖ ^ 2 * (p : ℝ)⁻¹ := by
    intro i hi
    have hi' : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases h2 : i < 2
    · simp only [hT, h2, if_true, norm_zero]; positivity
    · simp only [hT, h2, if_false, norm_mul, norm_pow]
      push_neg at h2
      rcases hi'.lt_or_eq with hlt | heq
      · have hd : (p : ℤ_[p]) ∣ (p.choose i : ℤ_[p]) := by
          exact_mod_cast Nat.cast_dvd_cast (hp.out.dvd_choose_self (by omega) hlt)
        obtain ⟨w, hw⟩ := hd
        rw [hw, norm_mul, hpn]
        have hw1 := PadicInt.norm_le_one w
        have : ‖x‖ ^ i ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) h2
        calc ‖x‖ ^ i * ((p : ℝ)⁻¹ * ‖w‖) ≤ ‖x‖ ^ 2 * ((p : ℝ)⁻¹ * 1) := by
              apply mul_le_mul this (mul_le_mul_of_nonneg_left hw1 hpinv.le) (by positivity)
                (by positivity)
          _ = _ := by ring
      · rw [heq, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
        have h3 : ‖x‖ ^ p ≤ ‖x‖ ^ 3 :=
          pow_le_pow_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) (by omega)
        calc ‖x‖ ^ p ≤ ‖x‖ ^ 3 := h3
          _ = ‖x‖ ^ 2 * ‖x‖ := by ring
          _ ≤ ‖x‖ ^ 2 * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hxp (by positivity)
  have hR : ‖∑ i ∈ Finset.range (p + 1), T i‖ ≤ ‖x‖ ^ 2 * (p : ℝ)⁻¹ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hTle
  have hpx : ‖(p : ℤ_[p]) * x‖ = (p : ℝ)⁻¹ * ‖x‖ := by rw [norm_mul, hpn]
  have hlt : ‖∑ i ∈ Finset.range (p + 1), T i‖ < ‖(p : ℤ_[p]) * x‖ := by
    rw [hpx]
    refine hR.trans_lt ?_
    have : ‖x‖ < 1 := hu
    nlinarith [mul_pos hxpos hpinv]
  intro heq
  have h0 : ‖u ^ p - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
  rw [hsum, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', hpx] at h0
  have : 0 < (p : ℝ)⁻¹ * ‖x‖ := mul_pos hpinv hxpos
  exact absurd h0 (ne_of_gt (lt_of_lt_of_le this (le_max_left _ _)))

theorem principalUnit_eq_one_of_pow_eq_one {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    ∀ (k : ℕ) {u : ℤ_[p]}, ‖u - 1‖ < 1 → 0 < k → u ^ k = 1 → u = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u hu hk h
  by_contra hne
  by_cases hpk : p ∣ k
  · obtain ⟨k', rfl⟩ := hpk
    have hk' : 0 < k' := Nat.pos_of_mul_pos_left hk
    have h1 : ‖u ^ p - 1‖ < 1 := (padicInt_norm_pow_sub_one_le₄ u p).trans_lt hu
    have h2 : (u ^ p) ^ k' = 1 := by rw [← pow_mul]; exact h
    have hlt : k' < p * k' := by
      have := hp.out.two_le
      nlinarith
    exact principalUnit_pow_prime_ne_one hp2 hu hne (ih k' hlt h1 hk' h2)
  · have := padicInt_norm_pow_sub_one_of_not_dvd₃ hu hpk
    rw [h, sub_self, norm_zero] at this
    exact hne (sub_eq_zero.1 (norm_eq_zero.1 this.symm))

end MumfordTateTateForms
