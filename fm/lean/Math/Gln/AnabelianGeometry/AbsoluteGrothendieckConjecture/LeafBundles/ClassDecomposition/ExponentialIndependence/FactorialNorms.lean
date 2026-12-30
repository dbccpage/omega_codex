import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialEstimates

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem norm_natCast_eq_one_of_not_dvd₃ {p m : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K m) ?_
  by_contra h
  push Not at h
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hK : (a : K) * (p : K) + (b : K) * (m : K) = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have h1 : ‖(a : K) * (p : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(a : K)‖ * ‖(p : K)‖ ≤ 1 * ‖(p : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K a
      _ < 1 := by simpa using hpK1
  have h2 : ‖(b : K) * (m : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(b : K)‖ * ‖(m : K)‖ ≤ 1 * ‖(m : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K b
      _ < 1 := by simpa using h
  have := IsUltrametricDist.norm_add_le_max ((a : K) * (p : K)) ((b : K) * (m : K))
  rw [hK, norm_one] at this
  exact absurd this (not_le.2 (max_lt h1 h2))

theorem norm_natCast_eq_inv_pow_padicValNat₂ {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {n : ℕ}
    (hn : n ≠ 0) : ‖(n : K)‖ = ((p : ℝ)⁻¹) ^ (padicValNat p n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n p
  have hnd := Nat.not_dvd_ordCompl hp hn
  have hv : n.factorization p = padicValNat p n := Nat.factorization_def _ hp
  conv_lhs => rw [← hdec]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hpK, norm_natCast_eq_one_of_not_dvd₃ hp hpK hnd,
    mul_one, hv]

theorem extendsPadicNorm_of_norm_prime {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.extendsPadicNorm K p := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [norm_natCast_eq_inv_pow_padicValNat₂ hp hpK hn.ne', padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn.ne'),
    padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, zpow_neg, zpow_natCast, inv_pow]

theorem fact_ge {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.expConvergenceRadius p ^ (n - 1) ≤ ‖((n.factorial : ℕ) : K)‖ := by
  have : Fact p.Prime := ⟨hp⟩
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.norm_factorial (extendsPadicNorm_of_norm_prime hp hpK) n

theorem padicValNat_factorial_prime_pow_mul_add_one {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    padicValNat p (p ^ k).factorial * (p - 1) + 1 = p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm (p ^ k) p, padicValNat_factorial_mul]
    set V := padicValNat p (p ^ k).factorial with hV
    set P := p ^ k with hP
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_le; omega⟩
    have hq' : p - 1 = q := by omega
    rw [hq'] at ih ⊢
    have e : p * P = P * q + P := by rw [hq]; ring
    rw [e]
    nlinarith [ih]

theorem fact_ppow {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) :
    ‖(((p ^ k).factorial : ℕ) : K)‖ = AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.expConvergenceRadius p ^ (p ^ k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [norm_natCast_eq_inv_pow_padicValNat₂ hp hpK (Nat.factorial_ne_zero _)]
  have hv := padicValNat_factorial_prime_pow_mul_add_one (p := p) k
  have he : p ^ k - 1 = padicValNat p (p ^ k).factorial * (p - 1) := by omega
  rw [he, mul_comm, pow_mul]
  have hom : AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.expConvergenceRadius p ^ (p - 1) = (p : ℝ)⁻¹ := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pow
  rw [hom]

theorem norm_ppow_add {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {k l : ℕ}
    (hl0 : l ≠ 0) (hl : l < p ^ k) : ‖((p ^ k + l : ℕ) : K)‖ = ‖((l : ℕ) : K)‖ := by
  have : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p l < k := by
    have hd : p ^ padicValNat p l ∣ l := pow_padicValNat_dvd
    have hle : p ^ padicValNat p l ≤ l := Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hd
    have hlt : p ^ padicValNat p l < p ^ k := lt_of_le_of_lt hle hl
    by_contra hc
    push Not at hc
    exact absurd hlt (not_lt.2 (Nat.pow_le_pow_right hp.pos hc))
  have hpk : ‖((p ^ k : ℕ) : K)‖ < ‖((l : ℕ) : K)‖ := by
    rw [Nat.cast_pow, norm_pow, hpK, norm_natCast_eq_inv_pow_padicValNat₂ hp hpK hl0]
    exact pow_lt_pow_right_of_lt_one₀ (by have := hp.pos; positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) hv
  rw [Nat.cast_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hpk.ne, max_eq_right hpk.le]

theorem fact_add {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (k m : ℕ)
    (hm : m < p ^ k) :
    ‖(((p ^ k + m).factorial : ℕ) : K)‖ = ‖(((p ^ k).factorial : ℕ) : K)‖ * ‖((m.factorial : ℕ) : K)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega)
    have hs := norm_ppow_add (K := K) hp hpK (k := k) (l := m + 1) (by omega) hm
    rw [← add_assoc, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, norm_mul,
      norm_mul, ih', show (p ^ k + m + 1 : ℕ) = p ^ k + (m + 1) by ring, hs]
    ring

theorem norm_sum_eq_of_dominant_term {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) (i0 : ι)
    (hi0 : i0 ∈ s) (h : ∀ i ∈ s, i ≠ i0 → ‖f i‖ < ‖f i0‖) : ‖∑ i ∈ s, f i‖ = ‖f i0‖ := by
  rw [← Finset.add_sum_erase s f hi0]
  rcases (s.erase i0).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, add_zero]
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  have hlt : ‖∑ i ∈ s.erase i0, f i‖ < ‖f i0‖ :=
    lt_of_le_of_lt hle (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

theorem exists_last_max_of_tendsto_zero (u : ℕ → ℝ) (h0 : ∀ j, 0 ≤ u j) (ht : Filter.Tendsto u Filter.atTop (nhds 0))
    (hne : ∃ j, u j ≠ 0) : ∃ d, 0 < u d ∧ (∀ j, u j ≤ u d) ∧ ∀ j, d < j → u j < u d := by
  obtain ⟨j0, hj0⟩ := hne
  have hpos : 0 < u j0 := lt_of_le_of_ne (h0 j0) (Ne.symm hj0)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  set S := Finset.range (max N (j0 + 1)) with hS
  have hj0S : j0 ∈ S := by rw [hS, Finset.mem_range]; omega
  have hSne : S.Nonempty := ⟨j0, hj0S⟩
  set Mx := S.sup' hSne u with hMx
  have hj0M : u j0 ≤ Mx := Finset.le_sup' u hj0S
  have hout : ∀ j, j ∉ S → u j < Mx := by
    intro j hj
    rw [hS, Finset.mem_range, not_lt] at hj
    exact lt_of_lt_of_le (hN j (le_trans (le_max_left _ _) hj)) hj0M
  have hall : ∀ j, u j ≤ Mx := by
    intro j
    by_cases hj : j ∈ S
    · exact Finset.le_sup' u hj
    · exact (hout j hj).le
  obtain ⟨i1, hi1, hyp423⟩ := Finset.exists_mem_eq_sup' hSne u
  set T := S.filter (fun j => u j = Mx) with hT
  have hTne : T.Nonempty := ⟨i1, Finset.mem_filter.2 ⟨hi1, hyp423.symm⟩⟩
  set d := T.max' hTne with hd
  have hdT : d ∈ T := Finset.max'_mem T hTne
  have hdM : u d = Mx := (Finset.mem_filter.1 hdT).2
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [hdM]; linarith
  · intro j; rw [hdM]; exact hall j
  · intro j hj
    rw [hdM]
    by_cases hjS : j ∈ S
    · refine lt_of_le_of_ne (hall j) ?_
      intro hEq
      have hjT : j ∈ T := Finset.mem_filter.2 ⟨hjS, hEq⟩
      have hjd : j ≤ d := Finset.le_max' T j hjT
      omega
    · exact hout j hjS

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
