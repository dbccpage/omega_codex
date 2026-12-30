import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
variable {F : Type} [NormedField F] {n : ℕ}

abbrev mx (g : GL (Fin n) F) : Mx n F := of.symm g.val
def gl (x : Mx n F) : GL (Fin n) F := if h : IsUnit (of x) then h.unit else 1
theorem isUnit_iff {x : Mx n F} : IsUnit (of x) ↔ (of x).det ≠ 0 := by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
theorem det_mx_ne_zero (g : GL (Fin n) F) : (of (mx g)).det ≠ 0 := isUnit_iff.1 g.isUnit
theorem mx_gl_of_det_ne_zero {x : Mx n F} (h : (of x).det ≠ 0) : mx (gl x) = x := by simp [gl, mx, isUnit_iff.2 h]
@[simp] theorem gl_toMatrix (g : GL (Fin n) F) : gl (mx g) = g := Units.ext (mx_gl_of_det_ne_zero (det_mx_ne_zero g))
theorem toMatrix_mul_eq_mul (g h : GL (Fin n) F) : mx (g * h) = mul (mx g) (mx h) := rfl
theorem toMatrix_one_eq_one : mx (1 : GL (Fin n) F) = one := rfl
theorem toMatrix_inv_eq_inv (g : GL (Fin n) F) : mx g⁻¹ = inv (mx g) := Matrix.coe_units_inv g
theorem det_eq_zero_or_exists_mx (x : Mx n F) : (of x).det = 0 ∨ ∃ g, x = mx g := (em _).imp_right fun h => ⟨gl x, (mx_gl_of_det_ne_zero h).symm⟩
theorem extend_toMatrix (c : GL (Fin n) F → ℂ) (g : GL (Fin n) F) : extend c (mx g) = c g := by
  have : IsUnit (of (mx g)) := g.isUnit
  rw [extend, dif_pos this]; congr 1; exact Units.ext rfl
theorem extend_zero (c : GL (Fin n) F → ℂ) {x : Mx n F} (h : (of x).det = 0) : extend c x = 0 := dif_neg fun h' => isUnit_iff.1 h' h
theorem weighted_zero (c : GL (Fin n) F → ℂ) (s : ℂ) {x : Mx n F} (h : (of x).det = 0) : weighted c s x = 0 := by simp [weighted, extend_zero c h]
def dp (s : ℂ) (x : Mx n F) : ℂ := Complex.exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)
theorem weighted_toMatrix (c : GL (Fin n) F → ℂ) (s : ℂ) (g : GL (Fin n) F) : weighted c s (mx g) = c g * dp s (mx g) := by rw [weighted, extend_toMatrix, dp]
theorem dp_congr (s : ℂ) {x y : Mx n F} (h : ‖(of x).det‖ = ‖(of y).det‖) : dp s x = dp s y := by rw [dp, dp, h]
theorem weighted_twoSided (c : GL (Fin n) F → ℂ) (s : ℂ) (g h : GL (Fin n) F) (hd : ‖(of (mx g)).det‖ * ‖(of (mx h)).det‖ = 1) (x : Mx n F) :
    weighted c s (mul (mul (mx g) x) (mx h)) = weighted (fun y => c (g * y * h)) s x := by
  rcases det_eq_zero_or_exists_mx x with h0 | ⟨y, rfl⟩
  · rw [weighted_zero _ _ h0, weighted_zero]; simp only [of_mul, det_mul, h0]; simp
  · rw [← toMatrix_mul_eq_mul, ← toMatrix_mul_eq_mul, weighted_toMatrix, weighted_toMatrix, dp_congr]
    simp only [toMatrix_mul_eq_mul, of_mul, det_mul, norm_mul]
    rw [mul_right_comm, hd, _root_.one_mul]
theorem weighted_sum {ι : Type} (S : Finset ι) (a : ι → ℂ) (c : ι → GL (Fin n) F → ℂ) (s : ℂ) (x : Mx n F) :
    weighted (fun g => ∑ i ∈ S, a i * c i g) s x = ∑ i ∈ S, a i * weighted (c i) s x := by
  rcases det_eq_zero_or_exists_mx x with h0 | ⟨y, rfl⟩
  · simp [weighted_zero _ _ h0]
  · simp only [weighted_toMatrix, Finset.sum_mul, _root_.mul_assoc]
theorem continuous_toMatrix₃ : Continuous (mx : GL (Fin n) F → Mx n F) := Units.continuous_val (M := Matrix (Fin n) (Fin n) F)
theorem inv_eq (x : Mx n F) : inv x = (of x).det⁻¹ • of.symm (of x).adjugate := by
  rw [inv, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
theorem continuous_adj : Continuous fun x : Mx n F => of.symm (of x).adjugate := Continuous.matrix_adjugate continuous_id
theorem continuous_gl {X : Type} [TopologicalSpace X] {f : X → Mx n F} (hf : Continuous f) (h : ∀ a, (of (f a)).det ≠ 0) : Continuous fun a => gl (f a) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact hf.congr fun a => (mx_gl_of_det_ne_zero (h a)).symm
  · refine Continuous.congr (f := fun a => (of (f a)).det⁻¹ • of.symm (of (f a)).adjugate) (((continuous_det.comp hf).inv₀ h).smul (continuous_adj.comp hf)) fun a => ?_
    rw [← inv_eq, ← mx_gl_of_det_ne_zero (h a), ← toMatrix_inv_eq_inv, gl_toMatrix]; rfl
theorem Moderate.nonneg {c : GL (Fin n) F → ℂ} (h : Moderate c) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ g, ‖c g‖ ≤ C * max ‖mx g‖ ‖mx g⁻¹‖ ^ N := by
  obtain ⟨C, N, h⟩ := h
  exact ⟨max C 0, N, le_max_right _ _, fun g => (h g).trans (by gcongr; exact le_max_left _ _)⟩
theorem Moderate.inverted {c : GL (Fin n) F → ℂ} (h : Moderate c) : Moderate (inverted c) := by
  obtain ⟨C, N, h⟩ := h
  exact ⟨C, N, fun g => by simpa only [inv_inv, max_comm, WeightedShifting.inverted] using h g⁻¹⟩

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
theorem Smooth.locallyConstant {x : V} (h : Smooth π x) : IsLocallyConstant fun g => π g x := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  have : Continuous fun y : GL (Fin n) F => g⁻¹ * y := by fun_prop
  filter_upwards [(IsOpen.preimage this h).mem_nhds (by simp : g ∈ _)] with y hy
  have : π (g⁻¹ * y) x = x := hy
  rw [← mul_inv_cancel_left g y, map_mul, Module.End.mul_apply, this]
theorem Smooth.continuous {x : V} (h : Smooth π x) (l : Module.Dual ℂ V) : Continuous (coef π l x) := (h.locallyConstant.comp l).continuous
theorem level_of_nhds {S : Set (GL (Fin n) F)} (h : S ∈ 𝓝 1) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ‖mx k - one‖ ≤ t → k ∈ S := by
  have o : IsOpen {x : Mx n F | (of x).det ≠ 0} := isOpen_ne_fun continuous_det continuous_const
  have c : ContinuousAt gl (one : Mx n F) :=
    (continuousOn_iff_continuous_restrict.2 (continuous_gl continuous_subtype_val fun a => a.2)).continuousAt (o.mem_nhds (by simp))
  obtain ⟨ε, h0, hε⟩ := Metric.mem_nhds_iff.1 (c (by rwa [← toMatrix_one_eq_one, gl_toMatrix]))
  filter_upwards [Ioo_mem_nhdsGT h0] with t ht k hk
  simpa using hε (a := mx k) (by simpa [dist_eq_norm] using hk.trans_lt ht.2)
theorem Smooth.level {x : V} (h : Smooth π x) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ‖mx k - one‖ ≤ t → π k x = x :=
  level_of_nhds (S := {k | π k x = x}) (IsOpen.mem_nhds h (by simp))
end

variable [MeasurableSpace F] [ProperSpace F] [BorelSpace F]
theorem measurable_inv : Measurable (inv : Mx n F → Mx n F) := by
  rw [funext inv_eq]
  exact continuous_det.measurable.inv.smul continuous_adj.measurable
theorem measurable_weighted {c : GL (Fin n) F → ℂ} (h : Continuous c) (s : ℂ) : Measurable (weighted c s) := by
  have o : IsOpen {x : Mx n F | (of x).det ≠ 0} := isOpen_ne_fun continuous_det continuous_const
  refine Measurable.mul ?_ (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (continuous_det.norm.measurable.log)).const_mul _))
  refine measurable_of_restrict_of_restrict_compl o.measurableSet ?_ ?_
  · refine Continuous.measurable ((h.comp (continuous_gl continuous_subtype_val fun a => a.2)).congr fun a => ?_)
    exact (extend_toMatrix c _).symm.trans (congrArg _ (mx_gl_of_det_ne_zero a.2))
  · exact (continuous_const (y := (0 : ℂ)).congr fun a => (extend_zero c (not_not.1 a.2)).symm).measurable

end WeightedShifting
