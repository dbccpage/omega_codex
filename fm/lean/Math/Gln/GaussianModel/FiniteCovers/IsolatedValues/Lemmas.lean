import Gln.GaussianModel.FiniteCovers.IsolatedValues.Hypotheses
import Gln.GaussianModel.Foundations.Flag.Main
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set
open scoped BigOperators

def threshold (b : ℕ) (i : Fin (2 * b ^ 9)) : ℝ := ((i : ℕ) + 1 / 2) * toleranceBound b - b

def barFun (b : ℕ) (x : ℝ) : ℝ := toleranceBound b * (∑ i, if threshold b i ≤ x then 1 else 0) - b

theorem tolerance_mul_pow (b : ℕ) : toleranceBound b * b ^ 9 = b := by
  obtain rfl | p := b.eq_zero_or_pos
  · simp
  · unfold toleranceBound; field_simp

theorem tolerance_mul_sum {b : ℕ} (f : Fin (2 * b ^ 9) → ℝ) : toleranceBound b * ∑ i, f i = 2 * b * 𝔼 i, f i := by
  rw [← Fintype.card_mul_expect, Fintype.card_fin]; push_cast
  linear_combination 2 * (𝔼 i, f i) * tolerance_mul_pow b

theorem threshold_rev {b : ℕ} (i : Fin (2 * b ^ 9)) : threshold b i.rev = -threshold b i := by
  rw [threshold, threshold, Fin.val_rev, Nat.cast_sub i.2]; push_cast
  linear_combination 2 * tolerance_mul_pow b

theorem threshold_ne_zero {b : ℕ} (i : Fin (2 * b ^ 9)) : threshold b i ≠ 0 := fun h => by
  have p : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  have : (2 * (i : ℕ) + 1 : ℝ) = 2 * b ^ 9 := mul_left_cancel₀ (tolerance_pos₂ p).ne' (by unfold threshold at h; linarith [tolerance_mul_pow b])
  norm_cast at this; omega

theorem barFun_eq (b : ℕ) (x : ℝ) : barFun b x = toleranceBound b * max (min (⌊(b : ℝ) ^ 8 * (x + b) + 1 / 2⌋ : ℝ) (2 * b ^ 9)) 0 - b := by
  obtain rfl | p := b.eq_zero_or_pos
  · simp [barFun, toleranceBound]
  have e (i) : threshold b i ≤ x ↔ i < ⌊(b : ℝ) ^ 8 * (x + b) + 1 / 2⌋.toNat := by
    rw [Int.lt_toNat, Int.lt_iff_add_one_le, Int.le_floor, threshold, toleranceBound, sub_le_iff_le_add, mul_inv_le_iff₀' (by positivity)]
    push_cast; constructor <;> intro <;> linarith
  simp only [barFun, e, Finset.sum_boole, Fin.card_filter_val_lt]
  congr 2
  generalize ⌊(b : ℝ) ^ 8 * (x + b) + 1 / 2⌋ = m
  have (N : ℕ) : ((min N m.toNat : ℕ) : ℤ) = max (min m N) 0 := by omega
  exact_mod_cast this _

theorem barFun_mem (b : ℕ) (x : ℝ) : barFun b x ∈ Icc (-b : ℝ) b := by
  have t : 0 ≤ toleranceBound b := by unfold toleranceBound; positivity
  have := mul_le_mul_of_nonneg_left (max_le (min_le_right (⌊(b : ℝ) ^ 8 * (x + b) + 1 / 2⌋ : ℝ) (2 * b ^ 9)) (by positivity : (0 : ℝ) ≤ _)) t
  rw [barFun_eq]
  exact ⟨by simp; positivity, by linarith [tolerance_mul_pow b]⟩

theorem abs_barFun_sub_le {b : ℕ} (p : 0 < b) (x : ℝ) : |barFun b x - x| ≤ max (toleranceBound b / 2) (|x| - b) := by
  have t := (tolerance_pos₂ p).le
  have e : toleranceBound b * ((b : ℝ) ^ 8 * (x + b)) = x + b := inv_mul_cancel_left₀ (by positivity) _
  have l := mul_le_mul_of_nonneg_left (Int.floor_le ((b : ℝ) ^ 8 * (x + b) + 1 / 2)) t
  have u := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one ((b : ℝ) ^ 8 * (x + b) + 1 / 2)).le t
  rw [barFun_eq, mul_max_of_nonneg _ _ t, mul_min_of_nonneg _ _ t, mul_left_comm, tolerance_mul_pow, mul_zero]
  simp only [mul_add (toleranceBound b), e] at l u
  generalize toleranceBound b * (⌊(b : ℝ) ^ 8 * (x + b) + 1 / 2⌋ : ℝ) = m at *
  have : (0 : ℝ) ≤ b := by positivity
  clear e; grind

theorem barFun_score (b : ℕ) : Score (barFun b) := by
  rw [funext (barFun_eq b)]
  exact (Score.add (-b)).comp <| (Score.mul (by unfold toleranceBound; positivity)).comp <| (Score.max 0).comp <| (Score.min _).comp <| Score.floor.comp <|
    (Score.add _).comp <| (Score.mul (by positivity)).comp (.add _)

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {b : ℕ} {y z : GaussianFoundations.Flag α}

def bar (b : ℕ) (y : GaussianFoundations.Flag α) : GaussianFoundations.Flag α := y.comp _ (barFun_score b)

@[simp] theorem map_bar (y : GaussianFoundations.Flag α) (f : Flag.Map α β) : (bar b y).map f = bar b (y.map f) := Flag.map_comp ..

theorem bar_lawSupportedIn_Icc (y : GaussianFoundations.Flag α) : (bar b y).LawSupportedIn (Icc (-b) b) := y.lawSupportedIn_comp _ measurableSet_Icc (barFun_mem b)

theorem bar_step (b : ℕ) (t : ℝ) : (∀ y : GaussianFoundations.Flag α, bar b y t = ⊥) ∨ (∀ y : GaussianFoundations.Flag α, bar b y t = ⊤) ∨ ∃ s, ∀ y : GaussianFoundations.Flag α, bar b y t = y s := 
  ((barFun_score b).cases t).imp (fun e y => y.comp_apply_bot _ fun x => not_le.1 (e x)) <|
    .imp (fun e y => y.comp_apply_top _ e) <| .imp fun _ e y => y.comp_apply _ e

theorem integral_mul_barFun (b : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {f g : Ω → ℝ} (h : Integrable f P) (m : Measurable g) :
    ∫ x, f x * barFun b (g x) ∂P = 2 * b * (𝔼 i, ∫ x in {x | threshold b i ≤ g x}, f x ∂P) - b * ∫ x, f x ∂P := by
  have S (i) : MeasurableSet {x | threshold b i ≤ g x} := m measurableSet_Ici
  simp only [← tolerance_mul_sum, ← integral_indicator (S _)]
  rw [← integral_finsetSum _ fun i _ => h.indicator (S i), ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_finsetSum _ fun i _ => h.indicator (S i)).const_mul _) (h.const_mul _)]
  congr 1 with x
  rw [barFun, mul_sub, mul_left_comm, Finset.mul_sum _ _ (f x), mul_comm (f x)]
  simp [indicator_apply]

theorem mean_bar (y : GaussianFoundations.Flag α) : (bar b y).mean = 2 * b * (𝔼 i, rk (y (threshold b i))) - b * rk (⊤ : α) := by
  simpa [bar, mean_comp, Ici_def] using integral_mul_barFun b y.law (integrable_const 1) measurable_id

theorem pair_bar (x y : GaussianFoundations.Flag α) : pair x (bar b y) = 2 * b * (𝔼 i, x.meanOn (y (threshold b i))) - b * x.mean := by
  rw [Flag.pair_comm, bar, pair_comp, integral_swap]
  simpa [meanOn_step, mul_comm] using integral_mul_barFun b _ (integrable_fst x y) measurable_snd

@[simp] theorem bar_zero : bar b (0 : GaussianFoundations.Flag α) = 0 := by
  have : ⌊(b : ℝ) ^ 8 * (0 + b) + 1 / 2⌋ = b ^ 9 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have p : (0 : ℝ) ≤ b ^ 9 := by positivity
  rw [bar, ← const_zero, const_comp, barFun_eq, this]; push_cast
  rw [min_eq_left (by linarith), max_eq_left p, tolerance_mul_pow, sub_self]

def IsNormal (y : GaussianFoundations.Flag α) : Prop := ∃ v, y.law = gaussianReal 0 v

namespace IsNormal
variable (h : IsNormal y)
include h

theorem law_eq : y.law = gaussianReal 0 (‖y‖ ^ 2).toNNReal := by
  obtain ⟨v, e⟩ := h
  have := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at this
  rw [norm_sq, e, this, Real.toNNReal_coe]

theorem rk_top : rk (⊤ : α) = 1 := by rw [← y.law_univ, h.law_eq, probReal_univ]

theorem rk_neg {t : ℝ} (ne : t ≠ 0) : rk (y (-t)) = 1 - rk (y t) := by
  rw [← h.rk_top, ← law_Iio, ← law_Ici]
  obtain ⟨v, e⟩ := h
  have z : gaussianReal 0 v {t} = 0 := by
    obtain rfl | p := eq_or_ne v 0
    · simp [ne]
    · exact gaussianReal_absolutelyContinuous 0 p (by simp)
  rw [e, measureReal_congr (Iio_ae_eq_Iic' z)]
  conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  simp

theorem law_le (n : 1 / 2 ≤ ‖y‖) : y.law ≤ volume := by
  rw [h.law_eq, gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 (by positivity)).ne']
  refine (withDensity_mono (.of_forall fun x => ?_)).trans withDensity_one.le
  refine ENNReal.ofReal_le_one.2 ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_))).trans (Real.exp_le_one_iff.2 ?_))
  · rw [Real.coe_toNNReal _ (by positivity)]; grw [← n, ← Real.two_le_pi]; norm_num
  · rw [neg_div, neg_nonpos]; positivity

theorem smul (c : ℝ) : IsNormal (c • y) := by
  obtain ⟨v, e⟩ := h
  exact ⟨_, by rw [smul_def, law_comp, e, gaussianReal_map_const_mul, mul_zero]⟩

theorem mean : y.mean = 0 := by rw [Flag.mean, h.law_eq, integral_id_gaussianReal]

theorem mean_bar (b : ℕ) : (bar b y).mean = 0 := by
  obtain rfl | p := b.eq_zero_or_pos
  · simp [Isolation.mean_bar]
  have : NeZero (2 * b ^ 9) := ⟨by positivity⟩
  have := Fintype.expect_equiv Fin.revPerm (fun i => 1 - rk (y (threshold b i))) (fun i => rk (y (threshold b i))) fun i => by
    simp [threshold_rev, h.rk_neg (threshold_ne_zero i)]
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at this
  rw [Isolation.mean_bar, h.rk_top]; linear_combination -b * this

theorem d2_bar_le (n : ‖y‖ ≤ 1) (hb : 100 ≤ b) : d2 (bar b y) y ≤ toleranceBound b := by
  have t := tolerance_pos₂ (by omega : 0 < b)
  have B : (100 : ℝ) ≤ b := by exact_mod_cast hb
  have I (s : ℝ) : Integrable (fun x => Real.exp (s * x)) y.law := h.law_eq ▸ integrable_exp_mul_gaussianReal s
  have M (s : ℝ) (e : s ^ 2 = 1) : ∫ x, Real.exp (s * x) ∂y.law ≤ 3 := by
    rw [h.law_eq, ← mgf, mgf_fun_id_gaussianReal]
    refine (Real.exp_le_exp.2 ?_).trans Real.exp_one_lt_three.le
    rw [Real.coe_toNNReal _ (by positivity), e]; nlinarith [y.norm_nonneg]
  have P (x : ℝ) : (barFun b x - x) ^ 2 ≤ (toleranceBound b / 2) ^ 2 + 2 / Real.exp b * (Real.exp (1 * x) + Real.exp (-1 * x)) := by
    rw [← sq_abs]
    obtain l | l := le_max_iff.1 (abs_barFun_sub_le (by omega : 0 < b) x)
    · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have := (Real.pow_div_factorial_le_exp _ (abs_nonneg _) 2).trans (Real.exp_le_exp.2 l)
    grw [Real.exp_sub, Real.exp_abs_le] at this
    norm_num [div_eq_mul_inv] at this ⊢; linarith
  have E : 16 / Real.exp b ≤ toleranceBound b ^ 2 := by
    rw [toleranceBound, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ b.cast_nonneg 50)
    rw [show (b : ℝ) ^ 50 = b ^ 34 * (b ^ 8) ^ 2 by ring, mul_div_right_comm]; gcongr
    grw [← B]; norm_num [Nat.factorial]
  have J := ((I 1).fun_add (I (-1))).const_mul (2 / Real.exp b)
  refine le_of_sq_le_sq ?_ t.le
  grw [bar, d2_comp_sq, integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).fun_add J) (.of_forall P),
    integral_add (integrable_const _) J, integral_const_mul, integral_add (I _) (I _), M 1 (by simp), M (-1) (by simp)]
  simp only [integral_const, law_univ, h.rk_top, one_smul, div_eq_mul_inv] at E ⊢
  linarith

theorem dist_step_le (n : 1 / 2 ≤ ‖y‖) (z : GaussianFoundations.Flag α) (t : ℝ) : dist (y t) (z t) ≤ 3 * √(dist y z) := by
  set d := dist (y t) (z t) with e
  have p : 0 ≤ d := dist_nonneg
  have A : (joint y z).real (Prod.fst ⁻¹' Icc (t - d / 4) (t + d / 4)) ≤ d / 2 := by
    rw [← map_measureReal_apply measurable_fst measurableSet_Icc, joint_fst]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((h.law_le n _).trans (by rw [Real.volume_Icc]; gcongr; linarith))
  have B := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs (d / 4)
  have C : (joint y z).real {p | t ≤ p.1 ∨ t ≤ p.2} ≤
      (joint y z).real ({p | t ≤ p.1 ∧ t ≤ p.2} ∪ Prod.fst ⁻¹' Icc (t - d / 4) (t + d / 4) ∪ {p | d / 4 ≤ |p.1 - p.2|}) :=
    measureReal_mono fun x => by
      simp only [mem_union, mem_preimage, mem_Icc, mem_ofPred_eq]; clear_value d; clear A B e n h; grind
  grw [measureReal_union_le, measureReal_union_le, A, joint_or, joint_and] at C
  rw [← dist_def] at B
  rw [dist_eq_rk] at e
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt dist_nonneg]; nlinarith

end IsNormal

theorem meanOn_of_joint (h : joint y z = y.law.prod z.law) (m : z.mean = 0) (t : ℝ) : z.meanOn (y t) = 0 := by
  rw [meanOn_step, joint_swap, h, Measure.prod_swap, show {p : ℝ × ℝ | t ≤ p.2} = univ ×ˢ Ici t by ext; simp]
  simpa [show ∫ x, x ∂z.law = 0 from m] using setIntegral_prod_mul (μ := z.law) (ν := y.law) (fun x => x) (fun _ => 1) univ (Ici t)

def defect (x τ y : GaussianFoundations.Flag α) : ℝ := ‖x‖ ^ 2 + ‖τ‖ ^ 2 + ‖y‖ ^ 2 + 2 * pair x τ - 2 * pair x y - 2 * pair y τ

theorem pair_add_pair_sub_le (V x τ y : GaussianFoundations.Flag α) : pair V x + pair V τ - pair V y ≤ ‖V‖ * √(defect x τ y) := by
  have e := Compl.isEmb (α := α)
  simp only [defect, ← e.pair, ← e.norm]
  generalize V.map Compl.emb = V, x.map Compl.emb = x, τ.map Compl.emb = τ, y.map Compl.emb = y
  have := (le_abs_self _).trans (abs_pair_sub_le (x + τ) y V)
  rw [Flag.pair_comm _ V, Flag.pair_comm _ V, mul_comm, d2_eq, Flag.norm_add_sq] at this
  grw [le_pair_add_right, this]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [le_pair_add_left x τ y, τ.pair_comm y])) V.norm_nonneg

end FiniteCoverTheory.Isolation
