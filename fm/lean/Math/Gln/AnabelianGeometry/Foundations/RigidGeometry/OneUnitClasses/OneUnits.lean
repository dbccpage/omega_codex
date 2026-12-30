import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {K : Type} [NormedCommRing K] (C : Ce K)
include C

theorem ultrametric_norm_add_le_max₃ (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  haveI := C.um.1; exact IsUltrametricDist.norm_add_le_max x y

theorem ultrametric_norm_sub_le_max₉ (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have := ultrametric_norm_add_le_max₃ C x (-y); rwa [← sub_eq_add_neg, norm_neg] at this

theorem projB_projB (x : K) : C.b (C.b x) = C.b x := by
  have := (C.sp x).2.2.2.2.2.2.2.2 1 C.B.one_mem; simpa using this

theorem projH_projB (x : K) : C.h (C.b x) = 0 := by
  have h1 := (C.sp (C.b x)).1
  rw [(C.sp x).2.2.2.2.2.2.1, projB_projB C x, zero_add] at h1
  simpa using h1

theorem projB_mem (x : K) : C.b x ∈ C.B :=
  ((C.sp (C.b x)).2.2.2.2.1).2 ⟨projH_projB C x, by rw [(C.sp x).2.2.2.2.2.2.1]; exact C.B.zero_mem⟩

theorem projA_mem (x : K) : C.a x ∈ C.A := ((C.sp (C.a x)).2.2.2.1).2 (C.sp x).2.2.2.2.2.1

theorem projH_projA (x : K) : C.h (C.a x) = 0 := by
  have h1 := (C.sp (C.a x)).1
  rw [(C.sp x).2.2.2.2.2.1, (C.sp x).2.2.2.2.2.2.2.1, add_zero] at h1
  simpa using h1

theorem projH_eq_sub_sub (x : K) : C.h x = x - C.a x - C.b x := by
  linear_combination (C.sp x).1

theorem projH_projH (x : K) : C.h (C.h x) = C.h x := by
  have e := projH_eq_sub_sub C x
  calc C.h (C.h x) = C.h (x - C.a x - C.b x) := by rw [← e]
  _ = C.h x := by rw [map_sub, map_sub, projH_projA, projH_projB, sub_zero, sub_zero]

theorem projA_projH (x : K) : C.a (C.h x) = 0 := by
  rw [projH_eq_sub_sub C x, map_sub, map_sub, (C.sp x).2.2.2.2.2.1, (C.sp x).2.2.2.2.2.2.1]; simp

theorem projB_projH (x : K) : C.b (C.h x) = 0 := by
  rw [projH_eq_sub_sub C x, map_sub, map_sub, (C.sp x).2.2.2.2.2.2.2.1, projB_projB]; simp

theorem norm_projH_le (x : K) : ‖C.h x‖ ≤ ‖x‖ := by
  rw [projH_eq_sub_sub C x]
  exact (ultrametric_norm_sub_le_max₉ C _ _).trans (max_le ((ultrametric_norm_sub_le_max₉ C _ _).trans (max_le le_rfl (C.sp x).2.1)) (C.sp x).2.2.1)

theorem projections_of_mem_A {x : K} (hx : x ∈ C.A) : C.a x = x ∧ C.b x = 0 ∧ C.h x = 0 := by
  have e : C.a x = x := ((C.sp x).2.2.2.1).1 hx
  have eb : C.b x = 0 := by have := (C.sp x).2.2.2.2.2.2.2.1; rwa [e] at this
  refine ⟨e, eb, ?_⟩
  rw [projH_eq_sub_sub, e, eb]; simp

theorem projH_eq_zero_of_mem_B {x : K} (hx : x ∈ C.B) : C.h x = 0 := (((C.sp x).2.2.2.2.1).1 hx).1

theorem projA_mem_B_of_mem_B {x : K} (hx : x ∈ C.B) : C.a x ∈ C.B := (((C.sp x).2.2.2.2.1).1 hx).2

theorem isClosed_subring_A : IsClosed (C.A : Set K) := by
  have hc : Continuous C.a :=
    AddMonoidHomClass.continuous_of_bound C.a 1 (fun x => by simpa using (C.sp x).2.1)
  have : (C.A : Set K) = {x | C.a x = x} := Set.ext fun x => (C.sp x).2.2.2.1
  rw [this]; exact isClosed_eq hc continuous_id

theorem norm_le_one_of_norm_sub_one_le_one₂ {v : K} (hv : ‖v - 1‖ ≤ 1) : ‖v‖ ≤ 1 := by
  have := ultrametric_norm_add_le_max₃ C (v - 1) 1; rw [sub_add_cancel] at this
  exact this.trans (max_le hv C.um.2.2.1)

theorem norm_mul_oneUnit_sub_one_le_max {x y : K} (hy : U1 y) : ‖x * y - 1‖ ≤ max ‖x - 1‖ ‖y - 1‖ := by
  have hy' : ‖y - 1‖ < 1 := hy
  have e : x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) := by ring
  rw [e]
  refine (ultrametric_norm_add_le_max₃ C _ _).trans (max_le ?_ (ultrametric_norm_add_le_max₃ C _ _))
  calc ‖(x - 1) * (y - 1)‖ ≤ ‖x - 1‖ * ‖y - 1‖ := norm_mul_le _ _
  _ ≤ ‖x - 1‖ * 1 := by gcongr
  _ ≤ max ‖x - 1‖ ‖y - 1‖ := by rw [mul_one]; exact le_max_left _ _

theorem exists_oneUnit_inverse_mem_closed_subring (S : Subring K) (hS : IsClosed (S : Set K)) {u : K} (hu : U1 u) (huS : u ∈ S) :
    ∃ v ∈ S, u * v = 1 ∧ ‖v - 1‖ ≤ ‖u - 1‖ := by
  haveI := C.um.2.1
  obtain ⟨t, rfl⟩ : ∃ t, u = 1 - t := ⟨1 - u, by ring⟩
  have htn : ‖t‖ < 1 := by have h0 : ‖1 - t - 1‖ < 1 := hu; simpa using h0
  have htS : t ∈ S := by have := S.sub_mem S.one_mem huS; simpa using this
  have hsum := summable_geometric_of_norm_lt_one htn
  refine ⟨∑' n, t ^ n, ?_, mul_neg_geom_series t htn, ?_⟩
  · refine hS.mem_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun n => ?_)
    exact Subring.sum_mem _ fun i _ => Subring.pow_mem _ htS _
  · have hm : (∑' n, t ^ n) * (1 - t) = 1 := geom_series_mul_neg t htn
    have en : ‖1 - t - 1‖ = ‖t‖ := by simp
    rw [en]
    generalize (∑' n, t ^ n) = v at hm ⊢
    have e : v - 1 = v * t := by linear_combination hm
    have h1 : ‖v - 1‖ ≤ ‖v‖ * ‖t‖ := by rw [e]; exact norm_mul_le _ _
    have h2 : ‖v‖ ≤ max ‖v - 1‖ 1 := by
      have := ultrametric_norm_add_le_max₃ C (v - 1) 1; rw [sub_add_cancel] at this
      exact this.trans (max_le_max le_rfl C.um.2.2.1)
    by_contra hc; push_neg at hc
    rcases le_or_gt ‖v - 1‖ 1 with h | h
    · have hv : ‖v‖ ≤ 1 := h2.trans (max_le h le_rfl)
      have : ‖v‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg t)
      linarith
    · have hv : ‖v‖ ≤ ‖v - 1‖ := h2.trans (max_le le_rfl h.le)
      have h3 : ‖v‖ * ‖t‖ ≤ ‖v - 1‖ * ‖t‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg t)
      have h4 : ‖v - 1‖ * ‖t‖ < ‖v - 1‖ * 1 := mul_lt_mul_of_pos_left htn (by linarith)
      linarith

theorem exists_oneUnit_inverse_norm_sub_one_le {u : K} (hu : U1 u) : ∃ v, u * v = 1 ∧ ‖v - 1‖ ≤ ‖u - 1‖ := by
  obtain ⟨v, -, h1, h2⟩ := exists_oneUnit_inverse_mem_closed_subring C ⊤ (by rw [Subring.coe_top]; exact isClosed_univ) hu (Subring.mem_top u)
  exact ⟨v, h1, h2⟩

end
end PadicSections.G.LocalCurveModels
