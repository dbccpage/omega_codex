import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.OneUnits
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {K : Type} [NormedCommRing K] (C : Ce K)
include C

theorem normalForm_iteration_estimate (x y : K) (hx : ‖x‖ < 1)
    (hy : y = (1 + x) * Ring.inverse ((1 + C.a x) * (1 + C.b x)) - 1) :
    1 + x = (1 + y) * (1 + C.a x) * (1 + C.b x) ∧ ‖y‖ ≤ ‖x‖ ∧
    max ‖C.a y‖ ‖C.b y‖ ≤ ‖x‖ * max ‖C.a x‖ ‖C.b x‖ ∧
    ‖C.h y - C.h x‖ ≤ ‖x‖ * max ‖C.a x‖ ‖C.b x‖ := by
  have ha : ‖C.a x‖ ≤ ‖x‖ := (C.sp x).2.1
  have hb : ‖C.b x‖ ≤ ‖x‖ := (C.sp x).2.2.1
  have hmx : max ‖C.a x‖ ‖C.b x‖ ≤ ‖x‖ := max_le ha hb
  have hm0 : 0 ≤ max ‖C.a x‖ ‖C.b x‖ := (norm_nonneg _).trans (le_max_left _ _)
  have h1 : U1 (1 + C.b x) := by
    show ‖1 + C.b x - 1‖ < 1; rw [add_sub_cancel_left]; exact hb.trans_lt hx
  have hσm : ‖(1 + C.a x) * (1 + C.b x) - 1‖ ≤ max ‖C.a x‖ ‖C.b x‖ := by
    have := norm_mul_oneUnit_sub_one_le_max C (x := 1 + C.a x) h1
    simpa only [add_sub_cancel_left] using this
  have hσ : U1 ((1 + C.a x) * (1 + C.b x)) := lt_of_le_of_lt hσm (hmx.trans_lt hx)
  obtain ⟨w, hw, hwn⟩ := exists_oneUnit_inverse_norm_sub_one_le C hσ
  have hW : Ring.inverse ((1 + C.a x) * (1 + C.b x)) = w := by
    have hu : IsUnit ((1 + C.a x) * (1 + C.b x)) := IsUnit.of_mul_eq_one w hw
    have h2 := Ring.mul_inverse_cancel _ hu
    calc Ring.inverse ((1 + C.a x) * (1 + C.b x))
        = Ring.inverse ((1 + C.a x) * (1 + C.b x)) * ((1 + C.a x) * (1 + C.b x) * w) := by
          rw [hw, mul_one]
    _ = w := by rw [← mul_assoc, mul_comm (Ring.inverse _) _, h2, one_mul]
  rw [hW] at hy
  have hwm : ‖w - 1‖ ≤ max ‖C.a x‖ ‖C.b x‖ := hwn.trans hσm
  have hw1 : ‖w‖ ≤ 1 := norm_le_one_of_norm_sub_one_le_one₂ C (hwm.trans (hmx.trans hx.le))
  have key : y - C.h x = C.h x * (w - 1) - C.a x * C.b x * w := by
    rw [hy]; linear_combination (-w) * (C.sp x).1 + hw
  have hkey : ‖y - C.h x‖ ≤ ‖x‖ * max ‖C.a x‖ ‖C.b x‖ := by
    rw [key]
    refine (ultrametric_norm_sub_le_max₉ C _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (norm_projH_le C x) hwm (norm_nonneg _) (norm_nonneg _))
    · calc ‖C.a x * C.b x * w‖ ≤ ‖C.a x‖ * ‖C.b x‖ * ‖w‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖x‖ * max ‖C.a x‖ ‖C.b x‖ * 1 :=
            mul_le_mul (mul_le_mul ha (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)) hw1
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) hm0)
      _ = ‖x‖ * max ‖C.a x‖ ‖C.b x‖ := mul_one _
  have hm1 : ‖x‖ * max ‖C.a x‖ ‖C.b x‖ ≤ ‖x‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (hmx.trans hx.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy]; linear_combination (-(1 + x)) * hw
  · have := ultrametric_norm_add_le_max₃ C (C.h x) (y - C.h x)
    rw [add_sub_cancel] at this
    exact this.trans (max_le (norm_projH_le C x) (hkey.trans hm1))
  · have ea : C.a y = C.a (y - C.h x) := by rw [map_sub, projA_projH, sub_zero]
    have eb : C.b y = C.b (y - C.h x) := by rw [map_sub, projB_projH, sub_zero]
    rw [ea, eb]
    exact max_le (((C.sp _).2.1).trans hkey) (((C.sp _).2.2.1).trans hkey)
  · have eh : C.h y - C.h x = C.h (y - C.h x) := by rw [map_sub, projH_projH]
    rw [eh]; exact (norm_projH_le C _).trans hkey

theorem exists_tendsto_prod_one_add_mem (S : Subring K) (hS : IsClosed (S : Set K)) {q : ℝ} (hq : q < 1) (e : ℕ → K)
    (heS : ∀ n, e n ∈ S) (he : ∀ n, ‖e n‖ ≤ q) (he' : ∀ n, ‖e n‖ ≤ q ^ n) :
    ∃ α ∈ S, ‖α - 1‖ ≤ q ∧ Tendsto (fun n => ∏ k ∈ Finset.range n, (1 + e k)) atTop (nhds α) := by
  haveI := C.um.2.1
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (he 0)
  have hb : ∀ n, (∏ k ∈ Finset.range n, (1 + e k)) ∈ S ∧ ‖(∏ k ∈ Finset.range n, (1 + e k)) - 1‖ ≤ q := by
    intro n; induction n with
    | zero => simp [hq0]
    | succ n ih =>
      rw [Finset.prod_range_succ]
      refine ⟨S.mul_mem ih.1 (S.add_mem S.one_mem (heS n)), ?_⟩
      have h1 : U1 (1 + e n) := by
        show ‖1 + e n - 1‖ < 1; rw [add_sub_cancel_left]; exact (he n).trans_lt hq
      refine (norm_mul_oneUnit_sub_one_le_max C h1).trans (max_le ih.2 ?_)
      rw [add_sub_cancel_left]; exact he n
  have hd : ∀ n, dist (∏ k ∈ Finset.range n, (1 + e k)) (∏ k ∈ Finset.range (n + 1), (1 + e k)) ≤ 1 * q ^ n := by
    intro n
    rw [dist_eq_norm, Finset.prod_range_succ,
      show ∀ P : K, P - P * (1 + e n) = -(P * e n) from fun P => by ring, norm_neg]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_le_one_of_norm_sub_one_le_one₂ C ((hb n).2.trans hq.le)) (he' n) (norm_nonneg _) zero_le_one)
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q 1 hq hd)
  refine ⟨α, hS.mem_of_tendsto hα (Eventually.of_forall fun n => (hb n).1), ?_, hα⟩
  exact le_of_tendsto ((continuous_norm.tendsto _).comp (hα.sub_const 1))
    (Eventually.of_forall fun n => (hb n).2)

theorem exists_oneUnit_normalForm {u : K} (hu : U1 u) : ∃ z, C.h z = z ∧ ‖z‖ ≤ ‖u - 1‖ ∧
    ∃ α ∈ C.A, ∃ β ∈ C.B, U1 α ∧ U1 β ∧ u = (1 + z) * α * β := by
  haveI := C.um.2.1
  obtain ⟨q, hqd⟩ : ∃ q, ‖u - 1‖ = q := ⟨_, rfl⟩
  have hq : q < 1 := hqd ▸ hu
  have hq0 : 0 ≤ q := hqd ▸ norm_nonneg _
  let T : K → K := fun x => (1 + x) * Ring.inverse ((1 + C.a x) * (1 + C.b x)) - 1
  let xs : ℕ → K := fun n => T^[n] (u - 1)
  have hs : ∀ n, xs (n + 1) = T (xs n) := fun n => Function.iterate_succ_apply' T n (u - 1)
  have hb : ∀ n, ‖xs n‖ ≤ q ∧ max ‖C.a (xs n)‖ ‖C.b (xs n)‖ ≤ q ^ n := by
    intro n; induction n with
    | zero =>
      refine ⟨hqd.le, ?_⟩
      rw [pow_zero]
      exact max_le ((((C.sp _).2.1).trans hqd.le).trans hq.le) ((((C.sp _).2.2.1).trans hqd.le).trans hq.le)
    | succ n ih =>
      have st := normalForm_iteration_estimate C (xs n) (xs (n + 1)) (ih.1.trans_lt hq) (hs n)
      refine ⟨st.2.1.trans ih.1, st.2.2.1.trans ?_⟩
      rw [pow_succ']
      exact mul_le_mul ih.1 ih.2 ((norm_nonneg _).trans (le_max_left _ _)) hq0
  have hx : ∀ n, ‖xs n‖ < 1 := fun n => (hb n).1.trans_lt hq
  have hd : ∀ n, dist (C.h (xs n)) (C.h (xs (n + 1))) ≤ 1 * q ^ n := by
    intro n
    have st := normalForm_iteration_estimate C (xs n) (xs (n + 1)) (hx n) (hs n)
    rw [dist_comm, dist_eq_norm, one_mul]
    refine st.2.2.2.trans ?_
    calc ‖xs n‖ * max ‖C.a (xs n)‖ ‖C.b (xs n)‖ ≤ 1 * q ^ n :=
          mul_le_mul (hx n).le (hb n).2 ((norm_nonneg _).trans (le_max_left _ _)) zero_le_one
    _ = q ^ n := one_mul _
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q 1 hq hd)
  have hpow : Tendsto (fun n => q ^ n) atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
  have ha0 : Tendsto (fun n => C.a (xs n)) atTop (nhds 0) :=
    squeeze_zero_norm (fun n => (le_max_left _ _).trans (hb n).2) hpow
  have hb0 : Tendsto (fun n => C.b (xs n)) atTop (nhds 0) :=
    squeeze_zero_norm (fun n => (le_max_right _ _).trans (hb n).2) hpow
  have hxH : Tendsto xs atTop (nhds H) := by
    have t := (ha0.add hb0).add hH
    rw [zero_add, zero_add] at t
    exact t.congr (fun n => (C.sp (xs n)).1)
  obtain ⟨α, hαA, hα1, hα⟩ := exists_tendsto_prod_one_add_mem C C.A (isClosed_subring_A C) hq (fun n => C.a (xs n))
    (fun n => projA_mem C _) (fun n => ((C.sp _).2.1).trans (hb n).1)
    (fun n => (le_max_left _ _).trans (hb n).2)
  obtain ⟨β, hβB, hβ1, hβ⟩ := exists_tendsto_prod_one_add_mem C C.B C.um.2.2.2 hq (fun n => C.b (xs n))
    (fun n => projB_mem C _) (fun n => ((C.sp _).2.2.1).trans (hb n).1)
    (fun n => (le_max_right _ _).trans (hb n).2)
  have hid : ∀ n, u = (1 + xs n) * (∏ k ∈ Finset.range n, (1 + C.a (xs k))) *
      (∏ k ∈ Finset.range n, (1 + C.b (xs k))) := by
    intro n; induction n with
    | zero => simp only [Finset.prod_range_zero, mul_one]; show u = 1 + (u - 1); ring
    | succ n ih =>
      have st := (normalForm_iteration_estimate C (xs n) (xs (n + 1)) (hx n) (hs n)).1
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      linear_combination ih + ((∏ k ∈ Finset.range n, (1 + C.a (xs k))) *
        (∏ k ∈ Finset.range n, (1 + C.b (xs k)))) * st
  have hlim := ((hxH.const_add 1).mul hα).mul hβ
  have hu' : u = (1 + H) * α * β := tendsto_nhds_unique (tendsto_const_nhds.congr hid) hlim
  have hcont : Continuous C.h :=
    AddMonoidHomClass.continuous_of_bound C.h 1 (fun x => by simpa using norm_projH_le C x)
  have hHH : C.h H = H := by
    have t1 := (hcont.tendsto H).comp hH
    exact tendsto_nhds_unique (t1.congr (fun n => projH_projH C _)) hH
  have hHn : ‖H‖ ≤ q := le_of_tendsto ((continuous_norm.tendsto H).comp hH)
    (Eventually.of_forall fun n => (norm_projH_le C _).trans (hb n).1)
  exact ⟨H, hHH, hqd ▸ hHn, α, hαA, β, hβB, hα1.trans_lt hq, hβ1.trans_lt hq, hu'⟩

end
end PadicSections.G.LocalCurveModels
