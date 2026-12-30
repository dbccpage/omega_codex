import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Properties
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.FlagsOfReadings
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Shtuka₂ FiniteCoverTheory.Flags Av
variable {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem isChartFlag_chart (S : System) {ι : Type} [Finite ι] {q : ι → Setoid Ω} (h : IsChart q) (c) :
    IsChartFlag S (S.chart q c) := ⟨ι, .ofFinite ι, q, c, h, rfl⟩

theorem isChartFlag_whole (S : System) (b : ℝ) : IsChartFlag S (S.whole Ω b) := isChartFlag_chart S isChart_bot _

theorem isChartFlag_zero (S : System) : IsChartFlag S (0 : S.Flag Ω) := by simpa using isChartFlag_whole (Ω := Ω) S 0

namespace IsChartFlag
variable {S : System} {y : S.Flag Ω} {z : S.Flag Ω'}

theorem len_eq (h : IsChartFlag S y) : GaussianFoundations.Flag.mean y = 0 := by
  obtain ⟨ι, _, q, c, h, rfl⟩ := h
  exact S.len_chart h c

theorem move (h : IsChartFlag S y) (e : Ω ≃ Ω') : IsChartFlag S (S.move e y) := by
  obtain ⟨ι, _, q, c, h, rfl⟩ := h
  exact S.move_chart e c h ▸ isChartFlag_chart S (h.comap e.symm) c

theorem oplus (h : IsChartFlag S y) (k : IsChartFlag S z) : IsChartFlag S (S.oplus y z) := by
  obtain ⟨ι, _, q, c, h, rfl⟩ := h
  obtain ⟨ι', _, q', c', k, rfl⟩ := k
  exact S.oplus_chart c c' h k ▸ isChartFlag_chart S (h.sum k) _

theorem dil (h : IsChartFlag S y) (t : ℝ) : IsChartFlag S ((t : ℝ) • y) := by
  obtain ⟨ι, _, q, c, h, rfl⟩ := h
  rw [← GaussianFoundations.Flag.smul_max, S.dil_chart h _ (le_max_right ..)]
  exact isChartFlag_chart S h _

theorem isChartFlag_add_whole (h : IsChartFlag S y) (b : ℝ) : IsChartFlag S (y + S.whole Ω b) := by
  obtain ⟨ι, _, q, c, h, rfl⟩ := h
  rw [S.whole_eq_chart h, S.chart_add_chart h]
  exact isChartFlag_chart S h _

theorem pair_whole (h : IsChartFlag S y) (b : ℝ) : GaussianFoundations.Flag.pair y (S.whole Ω b) + GaussianFoundations.Flag.pair y (S.whole Ω (-b)) = 0 := by
  obtain ⟨ι, _, q, c, h, rfl⟩ := h
  simp [S.whole_eq_chart h, S.pair_chart h]

theorem neutral {G : Type} {W : Marked G} {y : W.Flag Ω} (h : IsChartFlag W.toSystem y) : Neutral y := by
  obtain ⟨ι, _, q, c, h, rfl⟩ := h
  exact W.neutral_chart c h

end IsChartFlag

namespace Marked
variable {G : Type} [Finite G] (W : Marked G) {C : ℕ × G → W.Flag Ω} {C' : ℕ × G → W.Flag Ω'}

theorem neutral_whole (b : ℝ) : Neutral (W.whole Ω b) := (isChartFlag_whole _ b).neutral

theorem loc_move (e : Ω ≃ Ω') (C : ℕ × G → W.Flag Ω) (y : W.Flag Ω) : loc (fun v => W.move e (C v)) (W.move e y) = loc C y := by
  simp only [loc, W.J_move]

theorem deg_move (e : Ω ≃ Ω') (C : ℕ × G → W.Flag Ω) (y : W.Flag Ω) : deg (fun v => W.move e (C v)) (W.move e y) = deg C y := by
  rw [deg, deg, loc_move, W.height_move]

theorem average_move (e : Ω ≃ Ω') (h : IsMarking W.Split C) : av (fun v => W.move e (C v)) = W.move e (av C) := by
  have m := h.map (W.move e)
  refine av_eq_of_norm_sq_le_deg m (W.height_move e _ ▸ heightAverageNeTop h) (by rw [deg_move, deg_average h, W.size_move]) ?_
  have := deg_le h (W.height_move e.symm _ ▸ heightAverageNeTop m)
  rwa [← W.deg_move e, ← W.pair_move e, W.move_move, Equiv.symm_trans_self, W.move_refl] at this

theorem loc_oplus (h : IsMarking W.Split C) (k : IsMarking W.Split C') (y : W.Flag Ω) (z : W.Flag Ω') :
    loc (fun v => W.oplus (C v) (C' v)) (W.oplus y z) = loc C y + loc C' z + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean (av C') + GaussianFoundations.Flag.mean z * GaussianFoundations.Flag.mean (av C) := by
  have a := h.supp_J (GaussianFoundations.Flag.shift y (GaussianFoundations.Flag.mean z))
  have b := k.supp_J (GaussianFoundations.Flag.shift z (GaussianFoundations.Flag.mean y))
  have := mass_add a b
  rw [← loc, ← loc, loc_shift h, loc_shift k, ← mean_av h, ← mean_av k] at this
  refine Eq.trans (congrArg mass (funext fun v => ?_)) (this.trans (by ring))
  rw [W.J_oplus, J_shift_left, J_shift_left]; ring

theorem average_add_whole {b : ℕ × G → ℝ} (h : IsMarking W.Split C) (hb : IsMarking W.Split b) (k : ∀ v, IsChartFlag W.toSystem (C v)) :
    av (fun v => (C v + W.whole Ω (b v))) = (av C + W.whole Ω (mass b)) := by
  have o (t) : (W.whole Ω t + W.whole Ω (-t)) = 0 := by simp [W.whole_add_whole]
  have up {C : ℕ × G → W.Flag Ω} {b : ℕ × G → ℝ} (h : IsMarking W.Split C) (hb : IsMarking W.Split b)
      (k : ∀ v, IsChartFlag W.toSystem (C v)) (p : ∀ v, 0 ≤ b v) :
      av (fun v => (C v + W.whole Ω (b v))) = (av C + W.whole Ω (mass b)) := by
    simpa only [W.dil_whole _ (p _), W.dil_whole _ (mass_nonneg p), mul_one] using av_add_smul h hb p (fun v => (k v).neutral)
      (W.neutral_whole 1) (W.neutral_whole (-1)) (o 1) fun v => (k v).pair_whole 1
  have sp {C : ℕ × G → W.Flag Ω} (h : IsMarking W.Split C) (k : ∀ v, IsChartFlag W.toSystem (C v)) (t) :=
    (pair_average_split h (W.neutral_whole t) (W.neutral_whole (-t)) (o t) fun v => (k v).pair_whole t).2
  have assoc {x : W.Flag Ω} (s : ∀ t, GaussianFoundations.Flag.pair x (W.whole Ω t) + GaussianFoundations.Flag.pair x (W.whole Ω (-t)) = 0) (a b : ℝ) :
      ((x + W.whole Ω a : GaussianFoundations.Flag _) + W.whole Ω b : GaussianFoundations.Flag _) = (x + W.whole Ω (a + b) : GaussianFoundations.Flag _) := by
    have l (a b) : GaussianFoundations.Flag.pair (x + W.whole Ω a : GaussianFoundations.Flag _) (W.whole Ω b) = GaussianFoundations.Flag.pair x (W.whole Ω b) + a * b * Real.log (Nat.card Ω) := by
      have u := GaussianFoundations.Flag.le_pair_add_left x (W.whole Ω a) (W.whole Ω b)
      have v := GaussianFoundations.Flag.le_pair_add_left x (W.whole Ω a) (W.whole Ω (-b))
      rw [W.pair_whole] at u v
      linarith [pair_opposite_le (o b) (x + W.whole Ω a : GaussianFoundations.Flag _), s b]
    have u := GaussianFoundations.Flag.le_pair_add_left (W.whole Ω (-a)) (W.whole Ω (-b)) x
    have v := GaussianFoundations.Flag.le_pair_add_left x (W.whole Ω a) (x + W.whole Ω (a + b) : GaussianFoundations.Flag _)
    simp only [W.whole_add_whole, ← neg_add, GaussianFoundations.Flag.pair_comm _ x] at u
    simp only [GaussianFoundations.Flag.pair_comm _ (x + W.whole Ω (a + b) : GaussianFoundations.Flag _), l, GaussianFoundations.Flag.pair_add_self] at v
    refine (eq_add_of_norm_sq_le_pair ?_).symm
    simp only [GaussianFoundations.Flag.pair_comm _ (x + W.whole Ω (a + b) : GaussianFoundations.Flag _), l, GaussianFoundations.Flag.norm_add_sq, W.size_whole_sq]
    linarith [s a, s b, s (a + b)]
  have m := h.map₂ hb fun x t => (x + W.whole Ω t : GaussianFoundations.Flag _)
  have mk (v) := (k v).isChartFlag_add_whole (b v)
  have e := up m (hb.map abs) mk fun _ => abs_nonneg _
  simp only [fun v => assoc (k v).pair_whole] at e
  rw [up h (hb.map fun t => t + |t|) k fun _ => add_abs_nonneg _, mass_add hb.toSupp (hb.map abs).toSupp] at e
  simpa [assoc (sp h k), assoc (sp m mk)] using congrArg (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd · (W.whole Ω (-mass fun v => |b v|))) e.symm

variable [Group G]

theorem translateAverage_move (e : Ω ≃ Ω') (h : IsMarking W.Split C) (s : ℝ) (σ : G) :
    translateAverage (fun v => W.move e (C v)) s σ = W.move e (translateAverage C s σ) := by
  simp only [translateAverage, W.move_dil, ← W.average_move e (h.turn s σ), turn]; rfl

theorem translateAverage_oplus (h : IsMarking W.Split C) (k : IsMarking W.Split C') (s : ℝ) (σ : G) :
    translateAverage (fun v => W.oplus (C v) (C' v)) s σ = W.oplus (translateAverage C s σ) (translateAverage C' s σ) := by
  simp only [translateAverage, ← W.dil_oplus, ← W.average_oplus (h.turn s σ) (k.turn s σ), turn]; rfl

end Marked
end FiniteCoverTheory.DivisibilityMarkings
