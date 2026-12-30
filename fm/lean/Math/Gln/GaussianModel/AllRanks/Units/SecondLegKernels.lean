import Gln.GaussianModel.AllRanks.Units.RationalFunctionField
import Gln.GaussianModel.AllRanks.Theta.SecondLeg
import Gln.GaussianModel.AllRanks.Base.SpanningFrames

noncomputable section

namespace Grand.FarHeight
open GaussianFoundations GaussianFoundations.Galois Filter Topology Maass Function Far Theta 𝔸

variable {τ : Scale} {L : Lin} [World L] [Integers.Large L] [IsRich L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] (H : FarHeight W n)

theorem exists_size_K (w : Pos) (ψ : Profile (FarGroup n)) : ∃ s ≥ 0, ∀ (t : Pos) y, HasSize ((H.lineFrame (t * w)).K ((t.1 • ψ).about y)) (t * s * burden y) 0 := by
  obtain ⟨R, r, N, z, box⟩ := Height.exists_box (ψ.hasCompactSupport.comp_homeomorph shift)
  obtain ⟨c, le⟩ := ψ.exists_apply_le
  have B := basisConst_pos n; have w0 := w.2
  refine ⟨2 * basisConst n * (6 + R + N) * (w + max c 1), by positivity, fun t y => ?_⟩
  have z' := mul_ne_zero z (den_spec y.1).1; have n0 := norm_nonneg (real y.1); have t0 := t.2
  have r' : 1 ≤ R * (1 + ‖real y.1‖) := by nlinarith
  have sub : support ((t.1 • ψ).about y.1).divisorProfile ⊆ Scalar.box n (R * (1 + ‖real y.1‖)) (N * den y.1) := fun x h => by
    rw [mem_support, Divisor.divisorProfile_apply, about_shift] at h
    have ⟨a, b⟩ := @box (x - y.1) (subset_tsupport _ (right_ne_zero_of_mul h))
    rw [← sub_add_cancel x y.1]
    exact ⟨by grw [map_add, norm_add_le]; nlinarith, add_mem_lattice z (den_spec _).1 b (den_spec _).2⟩
  rw [lineFrame_K]
  refine ((H.isOffset_offsetOf _).hasSize_kernel (l := (_, _)) (t * w) r' z' sub (κ := t * max c 1) (by positivity) fun u => by
    show (t.1 • ψ).about y.1 u ≤ _
    rw [about_shift, Divisor.smul_apply, max_eq_left t0.le]; grw [le, ← le_max_left]).mono ?_ le_rfl
  have len := length_nonneg (toOffsets.symm y.2); have one := one_le_reach y.1; have := Real.log_nonneg r'
  have d : (1 : ℝ) ≤ den y.1 := mod_cast (den_spec y.1).1.bot_lt
  have a : Theta.reach y.1 ≤ burden y := (le_self_pow₀ one n.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
  have b : length (toOffsets.symm y.2) ≤ burden y := (le_max_right 1 _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one))
  have k : 2 + length (toOffsets.symm y.2) + 3 + Real.log (R * (1 + ‖real y.1‖)) + Real.log (N * den y.1 : ℕ) ≤ (6 + R + N) * burden y := by
    grw [Real.log_le_self (by positivity), Real.log_le_self (by positivity), Nat.cast_mul, (le_mul_of_one_le_right (by positivity) d).trans a,
      (le_mul_of_one_le_left (by positivity) (by simp)).trans a]
    linarith [one_le_burden y]
  rw [Positive.val_mul]; grw [min_le_left, k]; exact le_of_eq (by ring)

theorem exists_size_frame (O : Above H.line 0) (w : Pos) (ψ : Profile (FarGroup n)) : ∀ᶠ s in atTop, ∀ t : Pos,
    (general O.isGround).Size ((O.ext.frame (H.lineFrame (t * w))).K ((t.1 • ψ).about O.var.base)) (t * s) 0 ∧
    (general O.isGround).Size ((O.ext.frame (H.lineFrame (t * w))).K ((t.1 • ψ).about O.var.pt)) (t * s) 0 := by
  obtain ⟨s, pos, h⟩ := H.exists_size_K w ψ
  filter_upwards [eventually_ge_atTop (s * burden (0 : Pts n)), eventually_ge_atTop (2 * s)] with c l l' t
  have t0 := t.2; have m := H.lineFrame_mem (t * w); have mem := O.isOver.frames _ m
  refine ⟨General.size_const (O.var.const_K mem (O.var.rational_base.div _)) ?_, O.var.field_K mem _, fun Λ p => ?_⟩
  · rw [O.base, O.ext.K_about m, General.ofExt_emb]; exact (h t 0).mono (by grw [mul_assoc, l]) le_rfl
  refine Mean.Le.trans (M := offsetMean n) (Mean.ofWeight_le (mul_nonneg t0.le pos) (.of_forall fun y => ?_)) (by nlinarith)
  simp only [General.tilt]
  rw [O.var.val_K _ mem, O.ext.K_about m, General.ofExt_emb]
  exact ((h t y).tiltHt_le p).trans (by simp)

end Grand.FarHeight
