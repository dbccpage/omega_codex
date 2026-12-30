import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.GeometricData

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

theorem tendsto_cofinite_zero_of_finite_norm_ge {α : Type*} {f : α → ℂ_[q]}
    (H : ∀ δ : ℝ, 0 < δ → {x | δ ≤ ‖f x‖}.Finite) : Tendsto f cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  rw [Filter.eventually_cofinite]
  simpa [dist_zero_right, not_lt] using H δ hδ

theorem summable_padic_series_of_norm_le {ρ : ℝ} {a : ℕ → ℂ_[q]}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t : ℂ_[q]} (ht : ‖t‖ ≤ ρ) :
    Summable (fun n => a n * t ^ n) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun n => ?_) ha
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht n) (norm_nonneg _)

theorem norm_tsum_padic_series_le {ρ C : ℝ} {a : ℕ → ℂ_[q]} (hC : 0 ≤ C)
    (haC : ∀ n, ‖a n‖ * ρ ^ n ≤ C) {t : ℂ_[q]} (ht : ‖t‖ ≤ ρ) :
    ‖∑' n, a n * t ^ n‖ ≤ C := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC fun n => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht n)
    (norm_nonneg _)).trans (haC n)



noncomputable def ReexpandedCoeff (a : ℕ → ℂ_[q]) (t0 : ℂ_[q]) (k : ℕ) : ℂ_[q] :=
  ∑' n, ((n.choose k : ℕ) : ℂ_[q]) * a n * t0 ^ (n - k)

theorem norm_reexpansion_term_mul_pow_le {ρ : ℝ} {a : ℕ → ℂ_[q]} {t0 : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ) (n k : ℕ) :
    ‖((n.choose k : ℕ) : ℂ_[q]) * a n * t0 ^ (n - k)‖ * ρ ^ k ≤ ‖a n‖ * ρ ^ n := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans ht0
  rcases le_or_gt k n with hkn | hkn
  · rw [norm_mul, norm_mul, norm_pow]
    have h1 := IsUltrametricDist.norm_natCast_le_one ℂ_[q] (n.choose k)
    calc _ ≤ 1 * ‖a n‖ * ρ ^ (n - k) * ρ ^ k := by gcongr
      _ = _ := by rw [one_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
  · rw [Nat.choose_eq_zero_of_lt hkn]
    simpa using mul_nonneg (norm_nonneg (a n)) (pow_nonneg hρ n)

theorem reexpandedCoeff_le {ρ C : ℝ} {a : ℕ → ℂ_[q]} {t0 : ℂ_[q]} (hρ : 0 < ρ) (ht0 : ‖t0‖ ≤ ρ)
    (hC : 0 ≤ C) (k : ℕ) (haC : ∀ n, k ≤ n → ‖a n‖ * ρ ^ n ≤ C) :
    ‖ReexpandedCoeff a t0 k‖ * ρ ^ k ≤ C := by
  have hk : 0 < ρ ^ k := pow_pos hρ k
  rw [← le_div_iff₀ hk]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hC hk.le) fun n => ?_
  rw [le_div_iff₀ hk]
  rcases le_or_gt k n with hkn | hkn
  · exact (norm_reexpansion_term_mul_pow_le ht0 n k).trans (haC n hkn)
  · simp [Nat.choose_eq_zero_of_lt hkn, hC]

theorem reexpandedCoeff_tend {ρ : ℝ} {a : ℕ → ℂ_[q]} {t0 : ℂ_[q]} (hρ : 0 < ρ) (ht0 : ‖t0‖ ≤ ρ)
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) :
    Tendsto (fun k => ‖ReexpandedCoeff a t0 k‖ * ρ ^ k) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha (δ / 2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h := reexpandedCoeff_le (a := a) hρ ht0 (by positivity : (0:ℝ) ≤ δ / 2) k fun n hn => by
    have := hN n (hk.trans hn)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _))]
  linarith

theorem summable_reexpansion_coeff {ρ : ℝ} {a : ℕ → ℂ_[q]} {t0 : ℂ_[q]} (hρ : 0 < ρ) (ht0 : ‖t0‖ ≤ ρ)
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) (k : ℕ) :
    Summable (fun n => ((n.choose k : ℕ) : ℂ_[q]) * a n * t0 ^ (n - k)) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  have hk : 0 < ρ ^ k := pow_pos hρ k
  refine squeeze_zero_norm (fun n => ?_) (by simpa using ha.div_const (ρ ^ k))
  rw [le_div_iff₀ hk]
  exact norm_reexpansion_term_mul_pow_le ht0 n k

theorem hasSum_reexpandedCoeff {ρ : ℝ} {a : ℕ → ℂ_[q]} (hρ : 0 < ρ)
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0))
    {t0 s : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ) (hs : ‖s‖ ≤ ρ) :
    HasSum (fun k => ReexpandedCoeff a t0 k * s ^ k) (∑' n, a n * (t0 + s) ^ n) := by
  set T : ℕ × ℕ → ℂ_[q] := fun p =>
    ((p.1.choose p.2 : ℕ) : ℂ_[q]) * a p.1 * t0 ^ (p.1 - p.2) * s ^ p.2 with hT
  have hTle : ∀ p : ℕ × ℕ, ‖T p‖ ≤ ‖a p.1‖ * ρ ^ p.1 := fun p => by
    simp only [hT, norm_mul (_ * _ * _), norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs _)
      (norm_nonneg _)).trans (norm_reexpansion_term_mul_pow_le ht0 p.1 p.2)
  have hTt : Tendsto T cofinite (𝓝 0) := by
    refine tendsto_cofinite_zero_of_finite_norm_ge fun δ hδ => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha δ hδ
    refine (Finset.range N ×ˢ Finset.range N).finite_toSet.subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp
    have h1 : p.1 < N := by
      by_contra h
      have := hN p.1 (not_lt.1 h)
      rw [Real.dist_eq, sub_zero] at this
      linarith [(le_abs_self (‖a p.1‖ * ρ ^ p.1)), hTle p]
    have h2 : p.2 ≤ p.1 := by
      by_contra h
      have : T p = 0 := by simp [hT, Nat.choose_eq_zero_of_lt (not_le.1 h)]
      rw [this, norm_zero] at hp; linarith
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨h1, by omega⟩
  have hTs : Summable T := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hTt
  have h1 : HasSum (fun n => a n * (t0 + s) ^ n) (∑' p, T p) := by
    refine hTs.hasSum.prod_fiberwise fun n => ?_
    have hz : ∀ k ∉ Finset.range (n + 1), T (n, k) = 0 := fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp [hT, Nat.choose_eq_zero_of_lt (by omega : n < k)]
    have e : a n * (t0 + s) ^ n = ∑ k ∈ Finset.range (n + 1), T (n, k) := by
      rw [add_comm t0 s, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hT]; ring
    rw [e]; exact hasSum_sum_of_ne_finset_zero hz
  have h2 : HasSum (fun k => ReexpandedCoeff a t0 k * s ^ k) (∑' p, T p) := by
    have hsw : HasSum (T ∘ (Equiv.prodComm ℕ ℕ)) (∑' p, T p) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hTs.hasSum
    refine hsw.prod_fiberwise fun k => ?_
    exact (summable_reexpansion_coeff hρ ht0 ha k).hasSum.mul_right (s ^ k)
  rw [h1.tsum_eq]; exact h2

theorem reexpandedCoeff_der {ρ : ℝ} {a : ℕ → ℂ_[q]} {t0 : ℂ_[q]} (hρ : 0 < ρ) (ht0 : ‖t0‖ ≤ ρ)
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) (k : ℕ) :
    ReexpandedCoeff (fun n => ((n + 1 : ℕ) : ℂ_[q]) * a (n + 1)) t0 k =
      ((k + 1 : ℕ) : ℂ_[q]) * ReexpandedCoeff a t0 (k + 1) := by
  unfold ReexpandedCoeff
  rw [(summable_reexpansion_coeff hρ ht0 ha (k + 1)).tsum_eq_zero_add]
  simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : ((n + 1 : ℕ) : ℂ_[q]) * (n.choose k : ℂ_[q]) =
      ((n + 1).choose (k + 1) : ℂ_[q]) * ((k + 1 : ℕ) : ℂ_[q]) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Nat.add_sub_add_right n 1 k]
  linear_combination (a (n + 1) * t0 ^ (n - k)) * e

theorem reexpandedCoeff_zero (a : ℕ → ℂ_[q]) (t0 : ℂ_[q]) :
    ReexpandedCoeff a t0 0 = ∑' n, a n * t0 ^ n := by
  simp [ReexpandedCoeff]

end Y
end PadicSections
