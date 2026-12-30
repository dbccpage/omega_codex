import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps
import Mathlib.Analysis.Complex.Hadamard

open Filter Complex Topology Metric

noncomputable section
namespace GeneralLinearForms.Cyclic.Poly

def T (a : ℂ) (g : ℂ → ℂ) (s : ℂ) : ℂ := (1 / 2 : ℝ) • g s + (1 / 2 : ℝ) • g (s + a)
variable {a : ℂ} {V K : Set ℂ} {g : ℂ → ℂ}

theorem maps (hV : ∀ s ∈ V, s + a ∈ V) (c : Convex ℝ K) (h : ∀ s ∈ V, g s ∈ K) (M : ℕ) : ∀ s ∈ V, (T a)^[M] g s ∈ K :=
  Function.Iterate.rec (f := T a) (motive := fun g : ℂ → ℂ => ∀ s ∈ V, g s ∈ K) h (fun _ h s hs => c (h s hs) (h _ (hV s hs)) (by norm_num) (by norm_num) (by norm_num)) M
theorem diff (hV : ∀ s ∈ V, s + a ∈ V) (h : DifferentiableOn ℂ g V) (M : ℕ) : DifferentiableOn ℂ ((T a)^[M] g) V :=
  Function.Iterate.rec (f := T a) (motive := fun g => DifferentiableOn ℂ g V) h
    (fun _ h => (h.const_smul (1 / 2 : ℝ)).add ((h.comp (differentiableOn_id.add_const a) hV).const_smul (1 / 2 : ℝ))) M
theorem sums {ι : Type} {t : ι → ℂ → ℂ} {ω : ι → ℂ} (hV : ∀ s ∈ V, s + a ∈ V) (e : ∀ i s, t i (s + a) = ω i * t i s) (h : ∀ s ∈ V, HasSum (t · s) (g s)) (M : ℕ) :
    ∀ s ∈ V, HasSum (fun i => ((1 / 2 : ℝ) • (1 + ω i)) ^ M * t i s) ((T a)^[M] g s) := by
  induction M with
  | zero => simpa using h
  | succ M ih =>
    intro s hs
    rw [Function.iterate_succ_apply', T]
    convert ((ih s hs).const_smul (1 / 2 : ℝ)).add ((ih _ (hV s hs)).const_smul (1 / 2 : ℝ)) using 2 with i
    simp only [e, real_smul]; ring

open HadamardThreeLines in
theorem circles {c : ℂ} {C ε u : ℝ} (hu : 0 < u) (d : ∀ s ∈ closedBall c (Real.exp (2 * u)), DifferentiableAt ℂ g s ∧ ‖g s‖ ≤ C)
    (h : ∀ s ∈ sphere c 1, ‖g s‖ ≤ ε) : ‖g (c - Real.exp u)‖ ≤ ε ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) := by
  have m : ∀ w : ℂ, w.re ≤ 2 * u → c - cexp w ∈ closedBall c (Real.exp (2 * u)) := fun w hw => by simpa [norm_exp] using hw
  have := norm_le_interp_of_mem_verticalClosedStrip' (f := fun w => g (c - cexp w)) (z := u) (a := ε) (b := C) (l := 0) (u := 2 * u) (by linarith)
    ⟨by simpa using hu.le, by simp; linarith⟩
    (DifferentiableOn.diffContOnCl fun w hw => ((d _ (m w (closure_minimal (t := {w : ℂ | w.re ≤ 2 * u}) (fun _ h => h.2.le)
      (isClosed_le continuous_re continuous_const) hw))).1.comp w (by fun_prop)).differentiableWithinAt)
    ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact (d _ (m w hw.2)).2⟩ (fun w hw => h _ (by simpa [norm_exp] using hw)) fun w hw => (d _ (m w (le_of_eq hw))).2
  have e : u / (2 * u) = 1 / 2 := by field_simp
  simp only [ofReal_re, sub_zero, e] at this
  norm_num at this ⊢
  exact this

theorem key {ι : Type} {t : ι → ℂ → ℂ} {ω : ι → ℂ} {b : ι → ℝ} {U : Set ℂ} {C u : ℝ} {s₀ x : ℂ} (o : IsOpen U) (ha : a.re = 0) (hU : ∀ s ∈ U, s + a ∈ U)
    (d : DifferentiableOn ℂ g U) (hC : ∀ s ∈ U, ‖g s‖ ≤ C) (e : ∀ i s, t i (s + a) = ω i * t i s) (hω : ∀ i, ‖ω i‖ = 1 ∧ ω i ≠ 1) (hb : Summable b)
    (h : ∀ s ∈ U, 3 ≤ s.re → HasSum (t · s) (g s) ∧ ∀ i, ‖t i s‖ ≤ b i) (hV : ∀ s ∈ V, s + a ∈ V ∧ g s = x) (h0 : s₀ ∈ V) (hu : 0 < u)
    (h4 : 4 ≤ s₀.re + Real.exp u) (sub : closedBall (s₀ + Real.exp u) (Real.exp (2 * u)) ⊆ U) : x = 0 := by
  set r := fun i => ‖(1 / 2 : ℝ) • (1 + ω i)‖
  have r1 : ∀ i, 0 ≤ r i ∧ r i < 1 := fun i => ⟨norm_nonneg _, by simpa only [norm_one] using (norm_midpoint_lt_iff (x := (1 : ℂ)) (by simp [hω i])).2 (hω i).2.symm⟩
  have bd : ∀ M i, ‖r i ^ M * b i‖ ≤ ‖b i‖ := fun M i => by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (r1 i).1]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (r1 i).1 (r1 i).2.le)
  have lim := tendsto_tsum_of_dominated_convergence hb.norm (fun i => (tendsto_pow_atTop_nhds_zero_of_lt_one (r1 i).1 (r1 i).2).mul_const (b i)) (.of_forall bd)
  have := ge_of_tendsto' ((lim.rpow_const (p := 1 / 2) (.inr (by norm_num))).mul_const (C ^ (1 / 2 : ℝ))) (b := ‖x‖) fun M => by
    have := circles (g := (T a)^[M] g) (C := C) (ε := ∑' i, r i ^ M * b i) hu (fun s hs => ⟨(diff hU d M).differentiableAt (o.mem_nhds (sub hs)),
      mem_closedBall_zero_iff.1 (maps hU (convex_closedBall 0 C) (fun s hs => mem_closedBall_zero_iff.2 (hC s hs)) M s (sub hs))⟩) fun s hs => ?_
    · rwa [add_sub_cancel_right, show (T a)^[M] g s₀ = x from maps (fun s h => (hV s h).1) (convex_singleton x) (fun s h => (hV s h).2) M s₀ h0] at this
    have sU := sub (closedBall_subset_closedBall (Real.one_le_exp (by linarith)) (sphere_subset_closedBall hs))
    have s3 : 3 ≤ s.re := by
      have := (abs_le.1 ((abs_re_le_norm _).trans_eq (mem_sphere_iff_norm.1 hs))).1
      simp only [sub_re, add_re, ofReal_re] at this; linarith
    refine (sums (V := {s ∈ U | 3 ≤ s.re}) (fun s h => ⟨hU s h.1, by simpa [ha] using h.2⟩) e (fun s hs => (h s hs.1 hs.2).1) M s ⟨sU, s3⟩).norm_le_of_bounded
      (Summable.of_norm_bounded hb.norm (bd M)).hasSum fun i => ?_
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left ((h s sU s3).2 i) (pow_nonneg (r1 i).1 _)
  simpa using this

theorem logDeriv_quotient_bounded {L L' : ℂ → ℂ} (h : InStrips L L') (h' : InStrips L' L) (d' : Differentiable ℂ L') (R : ℝ) : ∃ (g : ℂ → ℂ) (C Y : ℝ),
    DifferentiableOn ℂ g {s | |s.re| < R ∧ Y < s.im} ∧ ∀ s : ℂ, |s.re| < R → Y < s.im → ‖g s‖ ≤ C ∧ (L s ≠ 0 → g s = logDeriv L s - logDeriv L' s) := by
  obtain ⟨F, C, Y, d, e⟩ := h (R + 1)
  obtain ⟨F', C', Y', dF, e'⟩ := h' R
  have o : IsOpen {s : ℂ | |s.re| < R + 1 ∧ Y < s.im} := (isOpen_lt continuous_re.abs continuous_const).inter (isOpen_lt continuous_const continuous_im)
  have sub : ∀ s : ℂ, |s.re| < R → max (Y + 1) Y' < s.im → closedBall s 1 ⊆ {s : ℂ | |s.re| < R + 1 ∧ Y < s.im} := fun s a b w hw => by
    have h1 := abs_le.1 ((abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hw))
    have h2 := abs_le.1 ((abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hw))
    simp only [sub_re, sub_im, abs_lt, max_lt_iff, Set.mem_ofPred_eq] at *
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, a.1, a.2, b.1]
  refine ⟨deriv F * F', C / 1 * C', max (Y + 1) Y', ((d.deriv o).mono fun s h => sub s h.1 h.2 (mem_closedBall_self zero_le_one)).mul
    (dF.mono fun s h => ⟨h.1, (max_lt_iff.1 h.2).2⟩), fun s a b => ?_⟩
  have n := o.mem_nhds (sub s a b (mem_closedBall_self zero_le_one))
  obtain ⟨x, y⟩ := e' s a (max_lt_iff.1 b).2
  have bd := norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (d.diffContOnCl_ball (sub s a b)) fun w hw =>
    have := sub s a b (sphere_subset_closedBall hw); (e w this.1 this.2).2
  refine ⟨(norm_mul _ _).trans_le (mul_le_mul bd y (norm_nonneg _) ((norm_nonneg _).trans bd)), fun h0 => ?_⟩
  have ev : L =ᶠ[𝓝 s] F * L' := mem_of_superset n fun w hw => (e w hw.1 hw.2).1
  have z : L s = F s * L' s := ev.eq_of_nhds
  have h1 : L' s ≠ 0 := fun c => h0 (by rw [z, c, mul_zero])
  have f : F' s = L' s / L s := by rw [x]; field_simp
  rw [logDeriv_apply, logDeriv_apply, ev.deriv_eq, deriv_mul (d.differentiableAt n) (d' s), Pi.mul_apply, f]
  field_simp
  rw [z]; ring

end GeneralLinearForms.Cyclic.Poly
