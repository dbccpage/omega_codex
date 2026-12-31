import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.PowerMapFixedElements
open Filter Topology
namespace PadicSections.G.LocalCurveModels
section
variable {C : Type} [NormedField C] {B : Type} [Field B]

theorem norm_sharp_neg₃ (sh : B →*₀ C) (x : B) : ‖sh (-x)‖ = ‖sh x‖ := by
  have h1 : ‖sh (-1)‖ = 1 := by
    have e : sh (-1) * sh (-1) = 1 := by rw [← map_mul]; simp
    have h := congrArg norm e
    rw [norm_mul, norm_one] at h
    have h0 := norm_nonneg (sh (-1))
    nlinarith [sq_nonneg (‖sh (-1)‖ - 1)]
  rw [neg_eq_neg_one_mul, map_mul, norm_mul, h1, one_mul]

variable [IsUltrametricDist C]

theorem norm_sharp_add_le_max {l : ℕ} (hl : (1 : ℝ) ≤ l) (sh : B →*₀ C)
    (hadd : ∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖) (a b : B) :
    ‖sh (a + b)‖ ≤ max ‖sh a‖ ‖sh b‖ := by
  have hlam : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have e : sh (a + b) = (sh (a + b) - sh a - sh b) + (sh a + sh b) := by ring
  rw [e]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ (IsUltrametricDist.norm_add_le_max _ _))
  calc _ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖ := hadd a b
    _ ≤ 1 * max ‖sh a‖ ‖sh b‖ := mul_le_mul_of_nonneg_right hlam (le_max_of_le_left (norm_nonneg _))
    _ = _ := one_mul _

@[instance_reducible]
def TiltNormedField (sh : B →*₀ C) (hm : ∀ a b, ‖sh (a + b)‖ ≤ max ‖sh a‖ ‖sh b‖) : NormedField B :=
  { (inferInstance : Field B) with
    norm := fun x => ‖sh x‖
    dist := fun x y => ‖sh (x - y)‖
    dist_self := fun x => by simp
    dist_comm := fun x y => by
      show ‖sh (x - y)‖ = ‖sh (y - x)‖
      rw [← neg_sub, norm_sharp_neg₃]
    dist_triangle := fun x y z => by
      show ‖sh (x - z)‖ ≤ ‖sh (x - y)‖ + ‖sh (y - z)‖
      rw [← sub_add_sub_cancel x y z]
      exact le_trans (hm _ _) (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
    eq_of_dist_eq_zero := fun {x y} h => by
      change ‖sh (x - y)‖ = 0 at h
      exact sub_eq_zero.mp ((map_eq_zero sh).mp (norm_eq_zero.mp h))
    dist_eq := fun x y => by
      show ‖sh (x - y)‖ = ‖sh (-x + y)‖
      rw [← norm_sharp_neg₃ sh (-x + y), neg_add, neg_neg, sub_eq_add_neg]
    norm_mul := fun a b => by simp only [map_mul, norm_mul] }

theorem isUltrametricDist_tiltNormedField (sh : B →*₀ C) (hm : ∀ a b, ‖sh (a + b)‖ ≤ max ‖sh a‖ ‖sh b‖) :
    letI := TiltNormedField sh hm; IsUltrametricDist B := by
  letI := TiltNormedField sh hm
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (by intro a b; exact hm a b)
end
end PadicSections.G.LocalCurveModels
