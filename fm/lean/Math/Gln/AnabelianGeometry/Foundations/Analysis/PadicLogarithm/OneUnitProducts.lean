import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.Exponential
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.Additivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_N3_Lsec
variable {K : Type} [NormedCommRing K] (C : Ce K)

theorem subring_A_isClosed : IsClosed (C.A : Set K) := by
  have hc : Continuous C.a := AddMonoidHomClass.continuous_of_bound C.a 1 (fun x => by simpa using (C.sp x).2.1)
  have e : (C.A : Set K) = {x | C.a x = x} := by ext x; exact (C.sp x).2.2.2.1
  rw [e]; exact isClosed_eq hc continuous_id

theorem projH_apply_of_mem_A (x : K) (hx : x ∈ C.A) : C.h x = 0 := by
  have ha : C.a x = x := ((C.sp x).2.2.2.1).1 hx
  have hb : C.b x = 0 := by have := (C.sp x).2.2.2.2.2.2.2.1; rwa [ha] at this
  have e := (C.sp x).1
  rw [ha, hb] at e
  linear_combination e

theorem projH_apply_of_mem_B (y : K) (hy : y ∈ C.B) : C.h y = 0 := (((C.sp y).2.2.2.2.1).1 hy).1

theorem norm_projH_le_of_ultrametric [IsUltrametricDist K] (w : K) : ‖C.h w‖ ≤ ‖w‖ := by
  have e : C.h w = w + -(C.a w) + -(C.b w) := by linear_combination (C.sp w).1
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)) ?_)
  · rw [norm_neg]; exact (C.sp w).2.1
  · rw [norm_neg]; exact (C.sp w).2.2.1

theorem oneUnit_isUnit_of_complete [CompleteSpace K] (u : K) (hu : U1 u) : IsUnit u := by
  have h : ‖1 - u‖ < 1 := by rw [norm_sub_rev]; exact hu
  have := (Units.oneSub (1 - u) h).isUnit
  simpa using this

theorem oneUnit_mul [IsUltrametricDist K] (u v : K) (hu : U1 u) (hv : U1 v) : U1 (u * v) := by
  unfold U1 at *
  have e : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hu)) hv)
  refine lt_of_le_of_lt (norm_mul_le _ _) ?_
  have := norm_nonneg (u - 1)
  nlinarith [norm_nonneg (v - 1)]
end LtL_N3_Lsec
end PadicSections.G.LocalCurveModels
