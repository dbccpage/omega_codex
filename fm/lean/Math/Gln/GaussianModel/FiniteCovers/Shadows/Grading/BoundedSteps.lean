import Gln.GaussianModel.Foundations.Flag.Main

namespace FiniteCoverTheory.Shadows.Grading
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Finset
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {a b c η R : ℝ} {t : ℕ → ℝ} {m : ℕ}

theorem meanOn_sub_le (y z : GaussianFoundations.Flag α) (Q : α) : y.meanOn Q - z.meanOn Q ≤ dist y z :=
  ((y.integrates_meanOn Q).sub (z.integrates_meanOn Q)).le (integrates_dist y z) fun t => by
    linarith [dist_inf_inf (y t) Q (z t) Q, le_of_abs_le (abs_rk_sub_le (y t ⊓ Q) (z t ⊓ Q)), dist_self Q]

theorem meanOn_eq_integral (h : y.LawSupportedIn (Set.Icc a b)) (l : a ≤ b) (Q : α) : ∫ t in a..b, rk (y t ⊓ Q) = y.meanOn Q - a * rk Q := by
  obtain ⟨lo, hi⟩ := lawSupportedIn_Icc_iff.1 h
  rw [intervalIntegral.integral_of_le l, ← meanOn_const]
  refine (((y.integrates_meanOn Q).sub ((const a).integrates_meanOn Q)).on measurableSet_Ioc fun t => ?_).2
  obtain k | k := le_or_gt t a
  · simp [const_apply, k, k.not_gt, top_unique (lo.ge.trans (y.antitone k))]
  obtain j | j := le_or_gt t b
  · simp [const_apply, k, k.not_ge, j]
  · simp [const_apply, k.not_ge, j.not_ge, hi t j]

theorem abs_integral_sub_sum {f : ℝ → ℝ} (anti : Antitone f) (h : ∀ u : ℕ, t u ∈ Set.Icc (a + u * η) (a + (u + 1) * η)) (p : 0 ≤ η) (n : ℕ) :
    |(∫ x in a..a + n * η, f x) - η * ∑ u ∈ range n, f (t u)| ≤ η * (f a - f (a + n * η)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have l : a + n * η ≤ a + (n + 1) * η := by linarith
    have lo := intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const anti.intervalIntegrable fun x m => anti m.2
    have hi := intervalIntegral.integral_mono_on (μ := volume) l anti.intervalIntegrable intervalIntegrable_const fun x m => anti m.1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at lo hi
    rw [sum_range_succ, Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (b := a + n * η) anti.intervalIntegrable anti.intervalIntegrable]
    rw [abs_le] at ih ⊢
    constructor <;> linarith [ih.1, ih.2, mul_le_mul_of_nonneg_left (anti (h n).1) p, mul_le_mul_of_nonneg_left (anti (h n).2) p]

theorem dist_clamp_le (s : z.LawSupportedIn (Set.Icc (c - η) (c + η))) (q : 0 < R) (sc) :
    dist (y.comp (fun x => max (min x (c + R)) (c - R)) sc) y ≤ rk (⊤ : α) * η + d2 y z ^ 2 / (4 * R) := by
  have i := (memLp_sub y z).integrable_sq.div_const (4 * R)
  rw [dist_comp, ← integral_fst y z fun x => |max (min x (c + R)) (c - R) - x|]
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((integrable_const η).add i) ((ae_snd y z s).mono fun p m => ?_)).trans ?_
  · have a : 0 ≤ (p.1 - p.2) ^ 2 / (4 * R) := by positivity
    have b : p.1 - p.2 - R ≤ (p.1 - p.2) ^ 2 / (4 * R) := by rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg (p.1 - p.2 - 2 * R)]
    have d : p.2 - p.1 - R ≤ (p.1 - p.2) ^ 2 / (4 * R) := by rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg (p.2 - p.1 - 2 * R)]
    simp only [Pi.add_apply, abs_le, max_def, min_def]
    split_ifs <;> constructor <;> linarith [m.1, m.2]
  · rw [integral_add' (integrable_const η) i, integral_div, d2_sq_eq_integral]; simp

theorem abs_sub_sum_le (y : GaussianFoundations.Flag α) (s : z.LawSupportedIn (Set.Icc (c - η) (c + η))) (p : 0 ≤ η) (q : 0 < R) (e : m * η = 2 * R)
    (h : ∀ u : ℕ, t u ∈ Set.Icc (c - R + u * η) (c - R + (u + 1) * η)) (Q : α) :
    |y.meanOn Q - z.meanOn Q - (η * ∑ u ∈ range m, rk (y (t u) ⊓ Q) - R * rk Q)| ≤ 3 * η * rk (⊤ : α) + d2 y z ^ 2 / (4 * R) := by
  have sc : Score fun x => max (min x (c + R)) (c - R) := (Score.max _).comp (.min _)
  have l : c - R ≤ c + R := by linarith
  have k : c - η ≤ c + η := by linarith
  have anti (y : GaussianFoundations.Flag α) : Antitone fun t => rk (y t ⊓ Q) := fun _ _ l => rk_mono (inf_le_inf_right _ (y.antitone l))
  have A := meanOn_eq_integral (y.lawSupportedIn_comp sc measurableSet_Icc fun x => ⟨le_max_right .., max_le (min_le_right ..) l⟩) l Q
  rw [intervalIntegral.integral_congr_ae (g := fun t => rk (y t ⊓ Q)) (.of_forall fun t m => by
    rw [Set.uIoc_of_le l] at m
    rw [y.comp_apply sc (t := t) (a := t) fun x => by simp only [le_max_iff, le_min_iff, m.2, m.1.not_ge, and_true, or_false]])] at A
  have B := abs_integral_sub_sum (anti y) h p m
  rw [show c - R + m * η = c + R by linarith, A, abs_le] at B
  have lo := intervalIntegral.integral_nonneg (μ := volume) k fun t _ => rk_nonneg (z t ⊓ Q)
  have hi := intervalIntegral.integral_mono_on (μ := volume) k (anti z).intervalIntegrable intervalIntegrable_const fun t _ => rk_mono inf_le_right
  simp only [meanOn_eq_integral s k, intervalIntegral.integral_const, smul_eq_mul] at lo hi
  rw [abs_le]
  constructor <;> linarith [B.1, B.2, dist_clamp_le (y := y) s q sc, meanOn_sub_le (y.comp _ sc) y Q, meanOn_sub_le y (y.comp _ sc) Q,
    dist_comm y (y.comp _ sc), mul_le_mul_of_nonneg_left (rk_le_top Q) p, mul_le_mul_of_nonneg_left (rk_le_top (y (c - R) ⊓ Q)) p,
    mul_nonneg p (rk_nonneg (y (c + R) ⊓ Q)), mul_nonneg p (rk_nonneg (⊤ : α))]

end FiniteCoverTheory.Shadows.Grading
