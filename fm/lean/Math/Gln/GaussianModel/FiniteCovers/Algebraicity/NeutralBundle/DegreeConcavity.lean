import Gln.GaussianModel.FiniteCovers.Averages.VariationalPrinciple
import Gln.GaussianModel.Foundations.Motives.Averages.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Host
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws MeasureTheory Filter Topology
open GaussianFoundations.Motives.Averages (IsGain)
open scoped ENNReal
variable {W : Lin} [World W] {g : W.SubspaceFlag → ℝ} {y z : W.SubspaceFlag}

structure IsLoc (g : W.SubspaceFlag → ℝ) : Prop where
  gain : IsGain 1 fun X => g (ind X)
  layers (z : W.SubspaceFlag) : Integrates (fun t => g (ind (z t)) - if t ≤ 0 then g (ind ⊤) else 0) (g z)

theorem isLoc_gain [Sheaves W] [Places W] {D : PrimeDivisors W Nat.Primes} {w m} (h : Avg D w 1 m) : IsLoc (Motives.Averages.gain D w 1 m) :=
  ⟨Motives.Averages.isGain h, by simpa only [Motives.Averages.average_eq h, IsGain.mean_flag] using Motives.Averages.integrates_gain h⟩

namespace IsLoc
variable (h : IsLoc g)
include h

theorem add_pair (a : W.SubspaceFlag) : IsLoc fun y => g y + pair a y := by
  refine ⟨⟨one_pos, by simpa only [pair_ind, meanOn_bot, add_zero] using h.gain.bot, fun {X Z} x z => ?_, ?_⟩,
    fun z => ((h.layers z).add (integrates_pair a z)).congr (fun t => by simp only [pair_ind, meanOn_top]; split_ifs <;> ring) rfl⟩
  · simp only [pair_ind]; linarith [h.gain.supermodular x z, meanOn_supermodular a X Z]
  obtain ⟨C, E, s, b⟩ := h.gain.bound
  refine ⟨C, fun k => E (k / 2) + spread a (2⁻¹ * k), .add (.even_add_odd (by simpa) (s.congr fun k => congrArg E (by omega)))
    (summable_spread a (by simp)), fun k X Z l => ?_⟩
  have u := meanOn_sub_le a 0 (2⁻¹ * k) l
  have w := meanOn_sub_le 0 a (2⁻¹ * k) l
  have c := abs_le.1 (b (k / 2) X Z l)
  have d := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := k) (n := 2)) (sub_nonneg.2 (rk_mono l))
  have n (y z : W.SubspaceFlag) : 0 ≤ excess y z (2⁻¹ * k) := by simp
  simp only [pair_ind, meanOn_zero, spread, abs_le, Nat.cast_ofNat] at u w d ⊢
  constructor <;> linarith [n a 0, n 0 a]

theorem isAverage : IsAverage (fun y => g y - y.height.toReal) h.gain.flag := by
  have I := h.layers
  rw [← h.gain.mean_flag] at I
  have i := ((I h.gain.flag).sub (integrates_pair h.gain.flag h.gain.flag)).congr (g := fun t => ht (h.gain.flag t))
    (fun t => by simp [h.gain.meanOn_step t]) rfl
  have f : h.gain.flag.height ≠ ∞ := by simpa only [Flag.height, eht_eq_ofReal_of_finiteHeight (h.gain.bundle_flag _)] using i.integrable.lintegral_lt_top.ne
  refine ⟨f, fun {z} f => ?_, by simp [(integrates_ht f).unique i fun _ => rfl]⟩
  have i := (integrates_pair h.gain.flag z).add (integrates_ht f)
  rw [sub_le_iff_le_add, ← i.eq, ← (I z).eq]
  exact integral_mono_ae (I z).integrable i.integrable ((ae_finiteHeight f).mono fun t b => by dsimp only; linarith [h.gain.le_meanOn b])

theorem le_add {M : ℝ} (hom : ∀ t > (0 : ℝ), ∀ y, g (t • y) = t * g y) (lip : ∀ y z, g y - g z ≤ d2 y z * M) (a : y.height ≠ ∞)
    (b : z.height ≠ ∞) : g y - y.height.toReal + (g z - z.height.toReal) ≤ g (y + z) - (y + z).height.toReal := by
  set c := g (y + z) - (g y - y.height.toReal + (g z - z.height.toReal)) with e
  have key (t : ℝ) (p : 0 < t) : ∃ x : W.SubspaceFlag, x.height ≠ ∞ ∧ x.height.toReal + t * d2 x (y + z) ^ 2 ≤ c + d2 x (y + z) * M := by
    obtain ⟨x, k⟩ : ∃ x : W.SubspaceFlag, IsAverage (fun x => g x + pair (t • (y + z)) x - x.height.toReal) (t • x) :=
      ⟨t⁻¹ • _, by rw [Flag.smul_smul _ p.le (inv_pos.2 p).le, mul_inv_cancel₀ p.ne', Flag.one_smul]; exact (h.add_pair _).isAverage⟩
    have u := add_le_add (k.le a) (k.le b)
    have w := k.eq
    have s : pair (y + z) y + pair (y + z) z ≥ ‖y + z‖ ^ 2 := by
      linarith [le_pair_add_left y z y, le_pair_add_left y z z, Flag.norm_add_sq y z, pair_self y, pair_self z, Flag.pair_comm y z]
    simp only [pair_smul_left _ _ p.le, pair_smul_right _ _ p.le, hom t p, height_smul, ENNReal.toReal_ofReal_mul _ _ p.le, Flag.norm_smul _ p.le] at u w
    have w : g x + t * pair (y + z) x - x.height.toReal = t * ‖x‖ ^ 2 := mul_left_cancel₀ p.ne' (by linarith)
    refine ⟨x, fun i => k.finite (by simp [i, p]), ?_⟩
    simp only [d2_sq, Flag.pair_comm x] at u ⊢
    linarith [lip x (y + z), mul_le_mul_of_nonneg_left s p.le, mul_le_mul_of_nonneg_left (le_pair_add_left y z x) p.le]
  choose! x f l using key
  have T : Converges x atTop (y + z) := by
    refine squeeze_zero' (g := fun t => √((2 * c + M ^ 2) / t)) (by simp) ((eventually_ge_atTop 1).mono fun t p => Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 ?_))
      (by simpa only [Real.sqrt_zero, id] using (tendsto_id.const_div_atTop (2 * c + M ^ 2)).sqrt)
    nlinarith [l t (by positivity), (x t).height.toReal_nonneg, sq_nonneg (d2 (x t) (y + z) - M), mul_le_mul_of_nonneg_right p (sq_nonneg (d2 (x t) (y + z)))]
  suffices (y + z).height.toReal ≤ c by linarith
  refine le_of_forall_pos_le_add fun ε q => ?_
  have E := ((eventually_gt_atTop 0).and ((Tendsto.mul_const M T).eventually_le_const (u := ε) (by simpa))).mono fun t k =>
    And.intro (f t k.1) (show (x t).height.toReal ≤ c + ε by linarith [l t k.1, k.2, mul_nonneg k.1.le (sq_nonneg (d2 (x t) (y + z)))])
  have n := ENNReal.toReal_nonneg.trans E.exists.choose_spec.2
  exact ENNReal.toReal_le_of_le_ofReal n (height_le_of_tendsto T.tendsto (E.mono fun _ k => (ENNReal.le_ofReal_iff_toReal_le k.1 n).2 k.2))

end IsLoc
end FiniteCoverTheory.DivisibilityMarkings.Host
