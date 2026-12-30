import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.Richardson

noncomputable section

namespace Grand.Entry

open Finset
open scoped ContDiff

def tentFunction₂ (x : ℝ) : ℝ := max (2 - x) 0 - 3 * max (1 - x) 0 + 2 * max (2⁻¹ - x) 0

theorem abs_sum_ramps_le {f : ℝ → ℝ} {k d g : ℕ → ℝ} {x Δ l : ℝ} (hΔ : 0 < Δ) (hl : 0 ≤ l) (hk : ∀ i, k (i + 1) = k i + Δ)
    (hd : ∀ i, d i * Δ = f (k i + Δ) - f (k i)) (hg : ∀ i, g i = max (k i - x) 0)
    (lip : ∀ a b, |a - x| ≤ Δ → |b - x| ≤ Δ → |f b - f a| ≤ l * |b - a|) (m : ℕ) :
    |∑ i ∈ range m, (d (i + 1) - d i) * g (i + 1) - (d m * g m - d 0 * g 0) + (f (x + g m) - f (x + g 0))| ≤ 2 * l * min (g m) Δ := by
  induction m with
  | zero => simp [hg]; positivity
  | succ m ih =>
    suffices |f (x + g (m + 1)) - f (x + g m) - d m * (g (m + 1) - g m)| ≤ 2 * l * (min (g (m + 1)) Δ - min (g m) Δ) from
      le_of_eq_of_le (congrArg abs (by rw [sum_range_succ]; ring)) ((norm_add_le_of_le (E := ℝ) ih this).trans_eq (by ring))
    simp only [hg, hk]
    obtain h | h := le_total x (k m)
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      exact le_trans (by simp [hd]) (mul_nonneg (by positivity) (sub_nonneg.2 (by gcongr; linarith)))
    obtain h' | h' := le_total (k m + Δ) x
    · simp [h, h']
    have : |d m| ≤ l := by
      have := lip (k m) (k m + Δ) (by grind) (by grind)
      rwa [← hd, add_sub_cancel_left, abs_mul, mul_le_mul_iff_left₀ (by positivity)] at this
    rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left hΔ.le, add_sub_cancel, add_zero, sub_zero]
    grw [abs_sub, lip x _ (by grind) (by grind), abs_mul, this, abs_of_nonneg (by linarith)]
    linarith

theorem exists_ramps {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (one : ∀ x ≤ 9 / 10, f x = 1) (zero : ∀ x ≥ 11 / 10, f x = 0) : ∃ K : ℝ, ∀ ε > 0,
    ∃ (m : ℕ) (a k : Fin m → ℝ), (∀ i, k i ∈ Set.Icc 2⁻¹ 2) ∧ ∑ i, |a i| ≤ K ∧ ∀ x, |f x - ∑ i, a i * max (k i - x) 0| ≤ ε * tentFunction₂ x := by
  have bound {j : ℕ} (h : j ≠ 0) : ∃ M, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
    refine (hf.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support (.intro (isCompact_Icc (a := 9 / 10) (b := 11 / 10)) fun x m => ?_)
    obtain ⟨a, e⟩ : ∃ a, f =ᶠ[nhds x] fun _ => a := (not_and_or.1 m).elim (fun l => ⟨1, (eventually_le_nhds (not_le.1 l)).mono one⟩)
      fun l => ⟨0, (eventually_ge_nhds (not_le.1 l)).mono zero⟩
    simp [(e.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne h]
  obtain ⟨L, hL⟩ := bound one_ne_zero
  obtain ⟨K, hK⟩ := bound two_ne_zero
  refine ⟨K, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (max 10 (4 * L / ε))
  obtain ⟨m₁, m₂⟩ := max_le_iff.1 hm
  have m0 : (0 : ℝ) < m := by linarith
  have small : (m : ℝ)⁻¹ ≤ 10⁻¹ := by gcongr
  have hΔ := inv_pos.2 m0
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℝ, ∀ i, k i = 2⁻¹ + i / m := ⟨_, fun _ => rfl⟩
  have succ (i) : k (i + 1) = k i + (m : ℝ)⁻¹ := by simp only [hk]; push_cast; ring
  let d (i) := (f (k i + (m : ℝ)⁻¹) - f (k i)) * m
  refine ⟨m, fun i => d (i + 1) - d i, fun i => k (i + 1), fun i => ?_, (sum_le_card_nsmul _ _ (K / m) fun i _ => ?_).trans_eq (by simp; field_simp), fun x => ?_⟩
  · simp only [hk]
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith [(div_le_one m0).2 (Nat.cast_le.2 i.2)]⟩
  · have := abs_fwdDiff_iter_le 2 hf hK (m : ℝ)⁻¹ (k i)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff, Real.norm_of_nonneg hΔ.le] at this
    simp only [d, succ, ← sub_mul]
    grw [abs_mul, this, abs_of_pos m0]
    exact le_of_eq (by field_simp)
  obtain ⟨l, hl, le, lip⟩ : ∃ l ≥ 0, 2 * l * (m : ℝ)⁻¹ ≤ ε * tentFunction₂ x ∧ ∀ a b, |a - x| ≤ (m : ℝ)⁻¹ → |b - x| ≤ (m : ℝ)⁻¹ → |f b - f a| ≤ l * |b - a| := by
    by_cases! h : 8 / 10 ≤ x ∧ x ≤ 12 / 10
    · refine ⟨L, (norm_nonneg _).trans (hL 0), ?_, fun a b _ _ => by simpa [fwdDiff] using abs_fwdDiff_iter_le 1 hf hL (b - a) a⟩
      grw [← show 2⁻¹ ≤ tentFunction₂ x by grind [tentFunction₂], mul_inv_le_iff₀ m0]
      linarith [(div_le_iff₀ hε).1 m₂]
    refine ⟨0, le_rfl, le_trans (by simp) (mul_nonneg hε.le (by grind [tentFunction₂])), fun a b ha hb => ?_⟩
    rw [abs_le] at ha hb
    obtain l | l := le_total x (8 / 10)
    · simp [one a (by linarith), one b (by linarith)]
    · simp [zero a (by linarith [h l]), zero b (by linarith [h l])]
  have := abs_sum_ramps_le (d := d) hΔ hl succ (fun i => mul_inv_cancel_right₀ m0.ne' _) (fun _ => rfl) lip m
  have k₀ : k 0 = 2⁻¹ := by simp [hk]
  have k₁ : k m = 2⁻¹ + 1 := by simp only [hk, div_self m0.ne']
  have d₀ : d 0 = 0 := by simp only [d]; rw [one _ (by linarith), one _ (by linarith)]; simp
  have d₁ : d m = 0 := by simp only [d]; rw [zero _ (by linarith), zero _ (by linarith)]; simp
  have f₀ : f (x + max (k 0 - x) 0) = f x := by
    obtain l | l := le_total (k 0) x
    · simp [l]
    · rw [max_eq_left (by linarith), one _ (by linarith), one _ (by linarith)]
  grw [d₀, d₁, f₀, zero (x + _) (by linarith [le_max_left (k m - x) 0]), min_le_right, le, sum_range] at this
  exact le_of_eq_of_le ((abs_sub_comm ..).trans (congrArg abs (by ring))) this

end Grand.Entry
