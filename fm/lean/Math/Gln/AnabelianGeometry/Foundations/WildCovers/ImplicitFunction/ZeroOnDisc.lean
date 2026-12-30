import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.RootInDisc

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

open Polynomial

noncomputable def PadicSeriesTruncation (g : ℕ → ℂ_[q]) (m : ℕ) : ℂ_[q][X] :=
  ∑ n ∈ Finset.range (m + 1), C (g n) * X ^ n

theorem padicSeriesTruncation_coeff (g : ℕ → ℂ_[q]) (m n : ℕ) :
    (PadicSeriesTruncation g m).coeff n = if n ≤ m then g n else 0 := by
  simp only [PadicSeriesTruncation, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem padicSeriesTruncation_eval (g : ℕ → ℂ_[q]) (m : ℕ) (s : ℂ_[q]) :
    (PadicSeriesTruncation g m).eval s = ∑ n ∈ Finset.range (m + 1), g n * s ^ n := by
  simp [PadicSeriesTruncation, eval_finsetSum]

theorem norm_tsum_sub_padicSeriesTruncation_le {ρ C : ℝ} (hC : 0 ≤ C) {g : ℕ → ℂ_[q]}
    (hg : Tendsto (fun n => ‖g n‖ * ρ ^ n) atTop (𝓝 0)) (m : ℕ)
    (hgC : ∀ n, m < n → ‖g n‖ * ρ ^ n ≤ C) {s : ℂ_[q]} (hs : ‖s‖ ≤ ρ) :
    ‖∑' n, g n * s ^ n - (PadicSeriesTruncation g m).eval s‖ ≤ C := by
  have hsum := summable_padic_series_of_norm_le hg hs
  rw [padicSeriesTruncation_eval, ← hsum.sum_add_tsum_nat_add (m + 1), add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC fun k => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs _)
    (norm_nonneg _)).trans (hgC _ (by omega))

theorem norm_tsum_sub_tsum_le_lipschitz {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) {g : ℕ → ℂ_[q]}
    (hg : Tendsto (fun n => ‖g n‖ * ρ ^ n) atTop (𝓝 0))
    (hgC : ∀ n, ‖g n‖ * ρ ^ n ≤ C) {s s' : ℂ_[q]} (hs : ‖s‖ ≤ ρ) (hs' : ‖s'‖ ≤ ρ) :
    ‖∑' n, g n * s ^ n - ∑' n, g n * s' ^ n‖ ≤ ‖s - s'‖ * (C / ρ) := by
  rw [← (summable_padic_series_of_norm_le hg hs).tsum_sub (summable_padic_series_of_norm_le hg hs')]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (div_nonneg hC hρ.le)) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (div_nonneg hC hρ.le)
  rw [← mul_sub, ← geom_sum₂_mul, norm_mul, norm_mul]
  have hgeo : ‖∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i)‖ ≤ ρ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ.le _)
      fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖s‖ ^ i * ‖s'‖ ^ (n - 1 - i) ≤ ρ ^ i * ρ ^ (n - 1 - i) := by gcongr
      _ = ρ ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have e : ρ ^ n = ρ ^ (n - 1) * ρ := by rw [← pow_succ]; congr 1; omega
  have h1 : ‖g n‖ * ρ ^ (n - 1) ≤ C / ρ := by
    rw [le_div_iff₀ hρ, mul_assoc, ← e]; exact hgC n
  calc ‖g n‖ * (‖∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i)‖ * ‖s - s'‖)
      ≤ ‖g n‖ * (ρ ^ (n - 1) * ‖s - s'‖) := by gcongr
    _ = (‖g n‖ * ρ ^ (n - 1)) * ‖s - s'‖ := by ring
    _ ≤ C / ρ * ‖s - s'‖ := by gcongr
    _ = _ := by ring


theorem padicSeriesTruncation_ne {g : ℕ → ℂ_[q]} (h0 : g 0 ≠ 0) (m : ℕ) : PadicSeriesTruncation g m ≠ 0 := by
  intro h
  have := congrArg (fun P => P.coeff 0) h
  simp [padicSeriesTruncation_coeff] at this
  exact h0 this

theorem exists_root_truncation_succ_near {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {g : ℕ → ℂ_[q]} (h0 : g 0 ≠ 0)
    (N L m : ℕ) (hN : 1 ≤ N) (hNm : N ≤ m) (hκN : κ = ‖g N‖ * ρ ^ N)
    (hL : ∀ n, L ≤ n → ‖g n‖ * ρ ^ n < κ) (hLp : 0 < L)
    (hm : ‖g (m + 1)‖ * ρ ^ (m + 1) ≤ κ) {s : ℂ_[q]} (hs : ‖s‖ ≤ ρ)
    (hs0 : (PadicSeriesTruncation g m).eval s = 0) :
    ∃ s', ‖s'‖ ≤ ρ ∧ (PadicSeriesTruncation g (m + 1)).eval s' = 0 ∧
      ‖s' - s‖ ≤ ρ * ((‖g (m + 1)‖ * ρ ^ (m + 1)) / κ) ^ ((L : ℝ)⁻¹) := by
  set P := PadicSeriesTruncation g (m + 1) with hPdef
  set η := ‖g (m + 1)‖ * ρ ^ (m + 1) with hη
  have hη0 : 0 ≤ η := mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)
  have hτ : ‖P.eval s‖ ≤ η := by
    rw [hPdef, padicSeriesTruncation_eval, Finset.sum_range_succ, ← padicSeriesTruncation_eval, hs0, zero_add,
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs _) (norm_nonneg _)
  set x := (η / κ) ^ ((L : ℝ)⁻¹) with hx
  have hq0 : 0 ≤ η / κ := div_nonneg hη0 hκ.le
  have hq1 : η / κ ≤ 1 := (div_le_one hκ).2 hm
  have hx0 : 0 ≤ x := Real.rpow_nonneg hq0 _
  have hx1 : x ≤ 1 := Real.rpow_le_one hq0 hq1 (by positivity)
  have hxL : x ^ L = η / κ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hq0, inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  set R := P.comp (X + C s) with hR
  have hRP : R.comp (X + C (-s)) = P := by
    rw [hR, comp_assoc]; simp
  obtain ⟨n, hNn, hn1⟩ := exists_norm_coeff_comp_X_add_C_le hρ.le R (s := -s) (by simpa using hs) N
  rw [hRP, hPdef, padicSeriesTruncation_coeff, if_pos (by omega), ← hκN] at hn1
  have hnL : n < L := by
    by_contra hc
    obtain ⟨k, hnk, hk⟩ := exists_norm_coeff_comp_X_add_C_le hρ.le P hs n
    rw [← hR, hPdef, padicSeriesTruncation_coeff] at hk
    split_ifs at hk with hkm
    · linarith [hL k (by omega)]
    · rw [norm_zero, zero_mul] at hk; linarith
  have hxn : x ^ L ≤ x ^ n := pow_le_pow_of_le_one hx0 hx1 hnL.le
  have key : ‖P.eval s‖ ≤ ‖R.coeff n‖ * (ρ * x) ^ n := by
    rw [mul_pow, ← mul_assoc]
    calc ‖P.eval s‖ ≤ η := hτ
      _ = κ * x ^ L := by rw [hxL]; field_simp
      _ ≤ ‖R.coeff n‖ * ρ ^ n * x ^ n := by gcongr
  obtain ⟨r, hr, hrs, hrρ⟩ := exists_root_near_of_norm_eval_le (mul_nonneg hρ.le hx0)
    (mul_le_of_le_one_right hρ.le hx1) (padicSeriesTruncation_ne h0 _) hs n (by omega) key
  exact ⟨r, hrρ, hr, hrs⟩


theorem exists_tsum_eq_zero_on_closedDisc {ρ : ℝ} (hρ : 0 < ρ) {g : ℕ → ℂ_[q]}
    (hg : Tendsto (fun n => ‖g n‖ * ρ ^ n) atTop (𝓝 0)) (N : ℕ) (hN : 1 ≤ N)
    (hgN : ‖g 0‖ ≤ ‖g N‖ * ρ ^ N) : ∃ s : ℂ_[q], ‖s‖ ≤ ρ ∧ ∑' n, g n * s ^ n = 0 := by
  by_cases h0 : g 0 = 0
  · refine ⟨0, by simpa using hρ.le, ?_⟩
    rw [tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
    simpa using h0
  set κ := ‖g N‖ * ρ ^ N with hκ
  have hκ0 : 0 < κ := lt_of_lt_of_le (norm_pos_iff.2 h0) hgN
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((hg.eventually (gt_mem_nhds hκ0)))
  have hNL : N < L := by
    by_contra h; exact lt_irrefl κ (hL N (by omega))
  set M0 := L with hM0
  have hstep : ∀ m, M0 ≤ m → ∀ s : ℂ_[q], ‖s‖ ≤ ρ → (PadicSeriesTruncation g m).eval s = 0 →
      ∃ s', ‖s'‖ ≤ ρ ∧ (PadicSeriesTruncation g (m + 1)).eval s' = 0 ∧
        ‖s' - s‖ ≤ ρ * ((‖g (m + 1)‖ * ρ ^ (m + 1)) / κ) ^ ((L : ℝ)⁻¹) :=
    fun m hm s hs hs0 => exists_root_truncation_succ_near hρ hκ0 h0 N L m hN (by omega) hκ hL (by omega)
      (hL (m + 1) (by omega)).le hs hs0
  choose! F hF using hstep
  have hD : ¬ ConstantTermDominates ρ (PadicSeriesTruncation g M0) := by
    intro hD
    have := hD N hN
    rw [padicSeriesTruncation_coeff, padicSeriesTruncation_coeff, if_pos (by omega), if_pos (by omega)] at this
    linarith
  obtain ⟨s0, hs0, hs0ρ⟩ := exists_root_norm_le_of_not_constantTermDominates hρ.le (padicSeriesTruncation_ne h0 M0) hD
  let u : ℕ → ℂ_[q] := fun k => Nat.rec s0 (fun k x => F (M0 + k) x) k
  have hu : ∀ k, ‖u k‖ ≤ ρ ∧ (PadicSeriesTruncation g (M0 + k)).eval (u k) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨hs0ρ, hs0⟩
    | succ k ih => exact ⟨(hF (M0 + k) (by omega) _ ih.1 ih.2).1,
        (hF (M0 + k) (by omega) _ ih.1 ih.2).2.1⟩
  have hdiff : ∀ k, ‖u (k + 1) - u k‖ ≤
      ρ * ((‖g (M0 + k + 1)‖ * ρ ^ (M0 + k + 1)) / κ) ^ ((L : ℝ)⁻¹) :=
    fun k => (hF (M0 + k) (by omega) _ (hu k).1 (hu k).2).2.2
  have hlim0 : Tendsto (fun k => ρ * ((‖g (M0 + k + 1)‖ * ρ ^ (M0 + k + 1)) / κ) ^ ((L : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖g (M0 + k + 1)‖ * ρ ^ (M0 + k + 1)) atTop (𝓝 0) :=
      hg.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩)
    have h2 := (h1.div_const κ).rpow_const (p := (L : ℝ)⁻¹) (Or.inr (by positivity))
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    rw [zero_div, Real.zero_rpow (inv_pos.2 hLpos).ne'] at h2
    simpa using h2.const_mul ρ
  have hcau : CauchySeq u := NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    (squeeze_zero_norm hdiff hlim0)
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcau
  have hsρ : ‖s‖ ≤ ρ :=
    le_of_tendsto ((continuous_norm.tendsto s).comp hs) (Eventually.of_forall fun k => (hu k).1)
  refine ⟨s, hsρ, ?_⟩
  obtain ⟨C, hC⟩ := hg.bddAbove_range
  have hC' : ∀ n, ‖g n‖ * ρ ^ n ≤ C := fun n => hC ⟨n, rfl⟩
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)).trans (hC' 0)
  have hA : Tendsto (fun k => ∑' n, g n * u k ^ n) atTop (𝓝 (∑' n, g n * s ^ n)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
      (fun k => norm_tsum_sub_tsum_le_lipschitz hρ hC0 hg hC' (hu k).1 hsρ) ?_)
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 hs).mul_const (C / ρ))
    simpa using this
  have hB : Tendsto (fun k => ∑' n, g n * u k ^ n) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun δ hδ => ?_
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hg (δ / 2) (by positivity)
    refine ⟨K, fun k hk => ?_⟩
    have ht := norm_tsum_sub_padicSeriesTruncation_le (C := δ / 2) (by positivity) hg (M0 + k)
      (fun n hn => by
        have := hK n (by omega)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le) (hu k).1
    rw [(hu k).2, sub_zero] at ht
    rw [dist_zero_right]
    linarith
  exact tendsto_nhds_unique hA hB

end Y
end PadicSections
