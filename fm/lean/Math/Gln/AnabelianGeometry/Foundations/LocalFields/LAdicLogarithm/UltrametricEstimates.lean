import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PadicLogLimitEstimates

open Filter Topology

section Ultra

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem expand (w : K) (m : ℕ) (hw : ‖w‖ ≤ 1) :
    ‖(1 + w) ^ m - 1 - (m : K) * w‖ ≤ ‖w‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : (1 + w) ^ (m + 1) - 1 - ((m + 1 : ℕ) : K) * w
        = (1 + w) * ((1 + w) ^ m - 1 - (m : K) * w) + (m : K) * w ^ 2 := by
      push_cast; ring
    rw [key]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have h1 : ‖1 + w‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hw)
      calc ‖1 + w‖ * ‖(1 + w) ^ m - 1 - (m : K) * w‖ ≤ 1 * ‖w‖ ^ 2 :=
            mul_le_mul h1 ih (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [norm_mul, norm_pow]
      calc ‖(m : K)‖ * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K m) (by positivity)
        _ = _ := one_mul _

theorem step (z : K) (l : ℕ) (hz : ‖z - 1‖ ≤ 1) :
    ‖z ^ l - 1 - (l : K) * (z - 1)‖ ≤ ‖z - 1‖ ^ 2 := by
  have := expand (z - 1) l hz
  simpa using this

theorem step_norm (z : K) (l : ℕ) (hz : ‖z - 1‖ ≤ 1) :
    ‖z ^ l - 1‖ ≤ max (‖(l : K)‖ * ‖z - 1‖) (‖z - 1‖ ^ 2) := by
  have e : z ^ l - 1 = (l : K) * (z - 1) + (z ^ l - 1 - (l : K) * (z - 1)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (step z l hz))
  rw [norm_mul]

end Ultra

section Gen

variable {K : Type*} [NormedField K]

def sq (l : ℕ) (x : K) (n : ℕ) : K := (x ^ (l ^ n) - 1) / (l : K) ^ n

theorem sq_zero (l : ℕ) (x : K) : sq l x 0 = x - 1 := by simp [sq]

theorem sq_mul (l : ℕ) (hl : (l : K) ≠ 0) (x y : K) (n : ℕ) :
    sq l (x * y) n = sq l x n + sq l y n + sq l x n * (sq l y n * (l : K) ^ n) := by
  have h : (l : K) ^ n ≠ 0 := pow_ne_zero _ hl
  simp only [sq, mul_pow]
  field_simp
  ring

theorem sq_add_tendsto (l : ℕ) (hl : (l : K) ≠ 0) (hl1 : ‖(l : K)‖ < 1) (x y L M : K)
    (hx : Tendsto (sq l x) atTop (𝓝 L)) (hy : Tendsto (sq l y) atTop (𝓝 M)) :
    Tendsto (sq l (x * y)) atTop (𝓝 (L + M)) := by
  have h0 : Tendsto (fun n : ℕ => (l : K) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hl1
  have := (hx.add hy).add (hx.mul (hy.mul h0))
  simp only [mul_zero, add_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  exact (sq_mul l hl x y n).symm

theorem sq_shift (l : ℕ) (x : K) (N m : ℕ) :
    sq l x (m + N) = sq l (x ^ (l ^ N)) m / (l : K) ^ N := by
  simp only [sq]
  rw [← pow_mul, ← pow_add, add_comm N m, pow_add (l : K), div_div]

end Gen

end PadicLogLimitEstimates
end G
end PadicSections
