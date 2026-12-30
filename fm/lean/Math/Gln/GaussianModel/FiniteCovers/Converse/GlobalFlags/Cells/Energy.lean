import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.Defs
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.FiniteSheetedFlows
import Gln.GaussianModel.FiniteCovers.Averages.Values.Cells
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Main

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Motives Filter MeasureTheory Set Metric Real
open GaussianFoundations.SlidingFunctions.Cells.Build (eventually_pow_le)
open scoped ENNReal

variable {X Y : Flow} {Γ : Type} [Group Γ] [Fintype Γ] {E : (Y → ℝ) → ℝ≥0∞} {F : (X → ℝ) → ℝ≥0∞} {ι : ℂˣ →ₜ* X}

def HasRound (E : (Y → ℝ) → ℝ≥0∞) (k : ℝ) : Prop := ∃ (U : Set Y) (x : Y) (s : ℝ), IsOpen U ∧ U ⊆ ball x s ∧ 2 * s ≤ exp (-k) ^ 3 ∧ |Y.pos x| ≤ s ∧
  E (constIndicatorProfile 1 U) + volume (ball x (2 * s)) < .ofReal (k ^ 2) * volume U

def Sheets.Cuts (P : Sheets Y X Γ) (E : (Y → ℝ) → ℝ≥0∞) (F : (X → ℝ) → ℝ≥0∞) (K : ℝ) : Prop := ∀ U b, IsOpen U → (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 1 / 8) →
  (∀ x ∈ U, X.pos x ≤ b) → ∑ γ, E (constIndicatorProfile 1 (P.above U γ)) ≤ F (constIndicatorProfile 1 U) + .ofReal (K * exp b) * volume U

namespace Sheets

theorem exp_small {k : ℝ} (l : 8 ≤ k) : exp (-k) < 1 / 8 := by rw [exp_neg, one_div]; gcongr; linarith [add_one_le_exp k]

theorem isFine_inter {I : Type} {U : I → Set X} {a b N : ℝ} (f : IsFine (X.pos ⁻¹' Icc a b) N U) (n : 0 ≤ N) :
    IsFine (X.pos ⁻¹' Icc a b) (N + 2) fun i => U i ∩ X.pos ⁻¹' Ioo a b := by
  refine ⟨fun i => (f.isOpen i).inter (isOpen_Ioo.preimage X.continuous_pos), fun _ _ n => (f.disjoint n).mono inter_subset_left inter_subset_left, fun η p => ?_⟩
  refine le_trans (measure_mono (μ := volume) (t := X.pos ⁻¹' Icc a b ∩ edge U η ∪ (X.pos ⁻¹' Icc a (a + η) ∪ X.pos ⁻¹' Icc (b - η) b)) ?_) ?_
  · refine fun z ⟨m, e⟩ => or_iff_not_imp_right.2 fun n => ⟨m, fun i s => e i (subset_inter s fun y d => ?_)⟩
    have := abs_lt.1 ((X.abs_pos_sub_le y z).trans_lt d)
    clear * - this n m; grind
  · grw [measure_union_le, measure_union_le, f.le η p]
    simp only [X.volume_preimage_pos measurableSet_Icc, Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel]
    rw [← ENNReal.ofReal_add p.le p.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]; gcongr; linarith

variable [Linear X] (H : HasNoDiffusionPart F ι)
include H

theorem linear_cells : ∀ᶠ k : ℝ in atTop, ∀ a b, b - a ∈ Icc 1 k → ∃ (n : ℕ) (U : Fin n → Set X), IsCells 0 a b k U ∧
    ∑ i, F (constIndicatorProfile 1 (U i)) ≤ .ofReal (k ^ 3 * exp b) := by
  obtain ⟨K, cells⟩ := Linear.exists_cells X
  obtain ⟨C, pC, e⟩ := H.strip_cells_le
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (K + 2 : ℝ), eventually_ge_atTop (9 * C), eventually_pow_le 2] with k big lK lC pow a b ⟨one, len⟩
  have small := exp_small big
  obtain ⟨n, V, -, f, -, diam⟩ := cells (exp (-k)) ⟨exp_pos _, by linarith⟩ a k (by linarith)
  have sub : Icc a b ⊆ Icc (a - k) (a + k) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨U, c⟩ : ∃ U : Fin n → Set X, IsCells 0 a b k U := ⟨_, (isFine_inter (f.mono (preimage_mono sub) le_rfl) (by positivity)).mono le_rfl (by
      have : K * k + 2 ≤ exp k := by nlinarith
      rw [exp_neg, div_inv_eq_mul, two_mul, exp_add]; nlinarith [add_one_le_exp k]),
    fun _ => inter_subset_right, fun i x m y n => diam i x m.1 y n.1 (sub (Ioo_subset_Icc_self m.2)), by simp⟩
  refine ⟨n, U, c, ?_⟩
  let ξ (t : ℕ) : ℝ := min (a + t / 2) (b - 1)
  have first (i) : F (constIndicatorProfile 1 (U i)) ≤ ∑ t ∈ .range (⌊2 * k⌋₊ + 1), F ((U i).indicator (constIndicatorProfile 1 (X.pos ⁻¹' Ioo (ξ t) (ξ t + 1)))) := by
    obtain ⟨t, l, s⟩ : ∃ t ≤ ⌊2 * k⌋₊, U i ⊆ X.pos ⁻¹' Ioo (ξ t) (ξ t + 1) := by
      obtain e | ⟨x, m⟩ := (U i).eq_empty_or_nonempty; · exact ⟨0, by simp [e]⟩
      have ⟨u, v⟩ := c.subset i m
      refine ⟨⌊max (2 * (X.pos x - a) - 1 / 2) 0⌋₊, Nat.floor_mono (max_le (by linarith) (by linarith)), fun z n => ?_⟩
      have h₁ := abs_le.1 ((X.abs_pos_sub_le ..).trans ((c.small i z n x m).trans small.le)); have ⟨h₂, h₃⟩ := c.subset i n
      have h₄ := Nat.floor_le (le_max_right (2 * (X.pos x - a) - 1 / 2) 0); have h₅ := Nat.lt_floor_add_one (max (2 * (X.pos x - a) - 1 / 2) 0)
      simp only [ξ, mem_preimage, mem_Ioo]
      generalize (⌊max (2 * (X.pos x - a) - 1 / 2) 0⌋₊ : ℝ) = t at *
      clear * - h₁ h₂ h₃ h₄ h₅; grind
    refine le_trans ?_ (Finset.single_le_sum (by simp) (Finset.mem_range_succ_iff.2 l))
    exact le_of_eq (congrArg _ (indicator_congr fun z m => (indicator_of_mem (s m) fun _ => (1 : ℝ)).symm))
  have second (t) (_ : t ∈ Finset.range (⌊2 * k⌋₊ + 1)) :
      ∑ i, F ((U i).indicator (constIndicatorProfile 1 (X.pos ⁻¹' Ioo (ξ t) (ξ t + 1)))) ≤ .ofReal (C * exp b * (3 * k)) := by
    have u : a ≤ ξ t := le_min (le_add_of_nonneg_right (by positivity)) (by linarith)
    have v : ξ t ≤ b - 1 := min_le_right ..
    have := e _ U 1 1 (ξ t) 1 (exp (2 * k)) one_pos (by simp) (one_le_exp (by linarith))
      (c.toIsFine.mono (fun z m => ⟨by linarith [m.1], by linarith [m.2]⟩) le_rfl) (by simp) fun _ _ => by simp; positivity
    simp only [one_mul, one_pow, mul_one, div_one, log_mul two_ne_zero (exp_ne_zero _), log_exp] at this
    grw [this, show log 2 + 2 * k ≤ 3 * k by linarith [log_le_self two_pos.le], show ξ t ≤ b by linarith]
  grw [Finset.sum_le_sum fun i _ => first i, Finset.sum_comm, Finset.sum_le_card_nsmul _ _ _ second, ← ENNReal.ofReal_nsmul, Finset.card_range, nsmul_eq_mul,
    Nat.cast_succ, Nat.floor_le (by positivity), show 2 * k + 1 ≤ 3 * k by linarith]
  gcongr ENNReal.ofReal ?_; field_simp; linarith

theorem cells (C : ℕ) : ∀ᶠ k : ℝ in atTop, ∀ {Y : Flow} {Γ : Type} [Group Γ] [Fintype Γ] {P : Sheets Y X Γ} {E}, P.Cuts E F (C * k) →
    ∀ {a b}, b - a ∈ Icc 1 k → ∃ (I : Type) (_ : Fintype I) (U : I → Set Y), IsCells E a b k U := by
  filter_upwards [linear_cells H, eventually_ge_atTop 8, eventually_ge_atTop (C : ℝ)] with k h big lC Y Γ _ _ P E cut a b m
  obtain ⟨n, U, c, e⟩ := h a b m
  refine ⟨_, inferInstance, _, P.isFine c.toIsFine (exp_nonneg _) (by linarith [m.2, add_one_le_exp (2 * k)]), fun i y m => by simpa using c.subset _ m.2,
    fun i x u y v => (P.dist_of_eq (u.1.trans v.1.symm)).trans_le (c.small _ _ u.2 _ v.2), ?_⟩
  have vol : ∑ i, volume (U i) ≤ .ofReal k := by
    grw [← measure_biUnion_finset (c.disjoint.set_pairwise _) fun i _ => (c.isOpen i).measurableSet, iUnion₂_subset fun i _ => c.subset i,
      X.volume_preimage_pos measurableSet_Ioo, Real.volume_Ioo, m.2]
  grw [Fintype.sum_prod_type, Finset.sum_le_sum fun i _ => cut (U i) b (c.isOpen i) (fun x u y v => (c.small i x u y v).trans (exp_small big).le)
    fun _ m => (c.subset i m).2.le, Finset.sum_add_distrib, e, ← Finset.mul_sum, vol, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), lC]
  gcongr ENNReal.ofReal ?_; field_simp; linarith

theorem linear_ball : ∃ K : ℕ, ∀ k ≥ 1, ∃ s ∈ Ioo 0 (exp (-k) ^ 3 / 4), F (constIndicatorProfile 1 (ball 1 s)) ≤ .ofReal (K * k) * volume (ball (1 : X) s) := by
  obtain ⟨K, one, h⟩ := LieCells.exists_ball X
  obtain ⟨C, pC, e⟩ := H.sum_le 1
  refine ⟨⌈C * (2 + 8 * K + 3)⌉₊, fun k l => ?_⟩
  have small : exp (-k) ^ 3 ≤ 1 := pow_le_one₀ (exp_nonneg _) (exp_le_one_iff.2 (by linarith))
  have lg : log (2 + K / (exp (-k) ^ 3 / 8)) ≤ (2 + 8 * K + 3) * k := by
    grw [show 2 + K / (exp (-k) ^ 3 / 8) ≤ (2 + 8 * K) / exp (-k) ^ 3 by field_simp; linarith, log_div (by positivity) (by positivity),
      log_le_self (x := 2 + 8 * K) (by positivity), log_pow, log_exp]
    push_cast; nlinarith
  have pℓ : 0 < exp (-k) ^ 3 := by positivity
  generalize exp (-k) ^ 3 = ℓ at *
  obtain ⟨s, ⟨a, b⟩, h⟩ := h (ℓ / 8) (by positivity)
  have ps : 0 < s := by linarith
  have pV : 0 < volume.real (ball (1 : X) s) := ENNReal.toReal_pos (measure_ball_pos _ _ ps).ne' measure_ball_lt_top.ne
  replace e := e Unit (fun _ => constIndicatorProfile 1 (ball 1 s)) 1 0 _ (K / (ℓ / 8) * volume.real (ball (1 : X) s)) one_pos pV (by positivity)
    (fun _ => LieCells.isOpenProfile_of_subset isOpen_ball ball_subset_closedBall) (fun _ => Cells.slab_mono zero_le_one fun z m => by
      have := abs_le.1 ((X.abs_pos_sub_le z 1).trans (mem_ball.1 m).le); simp at this; constructor <;> linarith)
    (by simp [LieCells.mass_slab_one_eq_volume measurableSet_ball]) (by simpa using h)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_pow, exp_zero, mul_one, mul_div_cancel_right₀ _ pV.ne'] at e
  refine ⟨s, ⟨ps, by linarith⟩, ?_⟩
  grw [e, lg, ← Nat.le_ceil, ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
  gcongr ENNReal.ofReal ?_; linarith

theorem round (C : ℕ) : ∀ᶠ k : ℝ in atTop, ∀ {Y : Flow} {Γ : Type} [Group Γ] [Fintype Γ] {P : Sheets Y X Γ} {E}, P.Cuts E F (C * k) → HasRound E k := by
  obtain ⟨K, h⟩ := linear_ball H
  obtain ⟨n, double⟩ := Linear.doubling X
  filter_upwards [eventually_ge_atTop 8, eventually_gt_atTop (K + C * exp 1 + 5 ^ n : ℝ)] with k big lC Y Γ _ _ P E cut
  obtain ⟨s, ⟨p, l⟩, e⟩ := h k (by linarith)
  have small := exp_small big
  have := pow_le_of_le_one (exp_nonneg (-k)) (by linarith) three_ne_zero
  have pos {x : X} (m : x ∈ ball 1 s) : |X.pos x| ≤ s := by simpa using (X.abs_pos_sub_le x 1).trans (le_of_lt m)
  have vol : volume (ball (1 : X) (5 * s)) ≤ .ofReal (5 ^ n * k) * volume (ball (1 : X) s) := by
    grw [← ofReal_measureReal measure_ball_lt_top.ne, double 1 1 s 5 p (by norm_num), ENNReal.ofReal_mul (by positivity), ofReal_measureReal measure_ball_lt_top.ne,
      ← show 1 ≤ k by linarith, mul_one]
  obtain ⟨γ, -, lt⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := fun γ => E (constIndicatorProfile 1 (P.above (ball 1 s) γ)) + volume (P.above (ball 1 (5 * s)) γ))
      (g := fun γ => .ofReal (k ^ 2) * volume (P.above (ball 1 s) γ)) <| by
    grw [Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_volume isOpen_ball, P.sum_volume isOpen_ball, vol,
      cut _ 1 isOpen_ball (fun x u y v => by linarith [mem_ball.1 u, mem_ball.1 v, dist_triangle_right x y 1]) fun x m => by linarith [le_of_abs_le (pos m)], e,
      ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.mul_lt_mul_left (measure_ball_pos _ _ p).ne' measure_ball_lt_top.ne ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
  obtain ⟨x, u⟩ : (P.above (ball 1 s) γ).Nonempty := nonempty_iff_ne_empty.2 fun e => by simp [e] at lt
  refine ⟨_, x, 2 * s, P.isOpen_above isOpen_ball γ, fun y v => ?_, by linarith, by linarith [P.g.pos_hom x ▸ pos u.2], lt.trans_le' ?_⟩
  · rw [mem_ball, P.dist_of_eq (v.1.trans u.1.symm)]; linarith [mem_ball.1 u.2, mem_ball.1 v.2, dist_triangle_right (P.g y) (P.g x) 1]
  · gcongr
    exact fun y (d : dist y x < _) => ⟨(P.eq_of_lt (by linarith)).trans u.1, mem_ball.2 (by linarith [P.dist_le y x, mem_ball.1 u.2, dist_triangle (P.g y) (P.g x) 1])⟩

end Sheets
end FiniteCoverTheory.Converse
