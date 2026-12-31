import Gln.GaussianModel.AllRanks.Chain.Field.Prime
import Gln.GaussianModel.AllRanks.Chain.Field.InfinitePlace
import Gln.GaussianModel.AllRanks.Chain.Field.Frames

noncomputable section

namespace Grand.Chain

open NumberField Real

variable {n j : ℕ} [HasField n] (c : Chain n) {t : ℝ} {N : Window}

open Classical in
def zInf (w : InfinitePlace (Fld n)) : ℝ := if w = c.place then c.z / w.mult else 0

theorem zInf_place : c.zInf c.place = c.z / c.place.mult := ite_eq_left rfl

theorem zInf_of_ne {w} (h : w ≠ c.place) : c.zInf w = 0 := ite_eq_right h

theorem zInf_nonneg (w) : 0 ≤ c.zInf w := by have := c.z_nonneg; unfold zInf; positivity

theorem zInf_of_sharp (h : c.z = 0) (w) : c.zInf w = 0 := by simp [zInf, h]

theorem sum_zInf_mul (f : InfinitePlace (Fld n) → ℝ) : ∑ w, c.zInf w * (w.mult * f w) = c.z * f c.place := by
  rw [Fintype.sum_eq_single c.place fun w h => by rw [c.zInf_of_ne h, zero_mul], zInf_place, ← mul_assoc, div_mul_cancel₀ _ InfinitePlace.mult_coe_ne_zero]

theorem sum_zInf : ∑ w, c.zInf w * w.mult = c.z := by simpa only [mul_one] using c.sum_zInf_mul fun _ => 1

namespace IsFixed

variable {c} (h : c.IsFixed)
include h

theorem fieldAnomaly_eq (a : (Fld n)ˣ) : c.fieldAnomaly a = -(c.zFin c.prime * log (FinitePlace.mk c.prime a.1)) - c.z * log (c.place a.1) := by
  obtain s | p := c.z_nonneg.eq_or_lt'
  · rw [h.fieldAnomaly_of_sharp s, s]; ring
  · rw [h.fieldAnomaly_of_z_pos p, c.zFin_of_z_pos p]; ring

theorem fieldAnomaly_eq_sum (a : (Fld n)ˣ) :
    c.fieldAnomaly a = -(∑ᶠ v, c.zFin v * log (FinitePlace.mk v a.1)) - ∑ w, c.zInf w * (w.mult * log (w a.1)) := by
  rw [h.fieldAnomaly_eq, sum_zInf_mul, finsum_eq_single _ c.prime fun v k => by rw [c.zFin_of_ne k, zero_mul]]

theorem exists_frame_linear (ht : t ∈ c.times N.mod) {f : FramedBall n N j} (e : f.ball = c.ball N t) : ∃ ρ, f.IsLinear ρ c.place := by
  obtain s | p := c.z_nonneg.eq_or_lt'
  · exact f.exists_isLinear_of_sharp (by rw [e, c.ball_of_sharp N s]; exact AtomicBall.isSharp_sharp _) (e ▸ c.points_ball N s ht)
      (fun a _ => h.int_mem_group N.mod s a) _
  obtain ⟨_, b, k⟩ := c.exists_isBlurred p
  obtain ⟨ρ, l⟩ := h.exists_isLinear k
  exact ((l.flow _).frame N).of_ball_eq (e.trans (k.ball_eq N t)).symm

end IsFixed

end Grand.Chain
