import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferentiationUnderGLIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem det_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : E → Matrix (Fin n) (Fin n) 𝕜)
    (h : ∀ a b, ContDiff ℝ ∞ fun y => M y a b) : ContDiff ℝ ∞ fun y => (M y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

def iv (y : V 𝕜 n) (c e : Fin n) : 𝕜 := (Matrix.of y)⁻¹ c e

theorem contDiffOn_inverse_entry (c e : Fin n) : ContDiffOn ℝ ∞ (fun y : V 𝕜 n => iv y c e) (U 𝕜 n) := by
  have h1 : ContDiff ℝ ∞ fun y : V 𝕜 n => (Matrix.of y).det := det_smooth _ fun a b => contDiff_apply_apply ℝ 𝕜 a b
  have h2 : ContDiff ℝ ∞ fun y : V 𝕜 n => (Matrix.of y).adjugate c e := by
    simp only [Matrix.adjugate_apply]
    refine det_smooth _ fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply_apply ℝ 𝕜 a b
  have h3 : ∀ y : V 𝕜 n, iv y c e = ((Matrix.of y).det)⁻¹ * (Matrix.of y).adjugate c e := by
    intro y; simp [iv, Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [h3]
  exact (h1.contDiffOn.inv fun y hy => hy).mul h2.contDiffOn

def un (y : V 𝕜 n) (hy : y ∈ U 𝕜 n) : GL (Fin n) 𝕜 :=
  ((Matrix.isUnit_iff_isUnit_det (Matrix.of y)).2 (isUnit_iff_ne_zero.2 hy)).unit

theorem val_unitOf₂ (y : V 𝕜 n) (hy : y ∈ U 𝕜 n) : vl (un y hy) = y := rfl

theorem unitOf_val₂ (h : GL (Fin n) 𝕜) (hy : vl h ∈ U 𝕜 n) : un (vl h) hy = h := Units.ext rfl

theorem unitOf_inv_apply (y : V 𝕜 n) (hy : y ∈ U 𝕜 n) (a b : Fin n) : (un y hy).inv a b = iv y a b := by
  have : ((un y hy)⁻¹).val = ((un y hy).val)⁻¹ := Matrix.coe_units_inv _
  exact congrFun (congrFun this a) b

theorem nb (h : GL (Fin n) 𝕜) : ∃ C : ℝ, ∀ᶠ y in 𝓝 (vl h), ∃ hy : y ∈ U 𝕜 n, HasEntriesBoundedBy C (un y hy) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a b, ‖vl h a b‖ < C ∧ ‖iv (vl h) a b‖ < C := by
    obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : Fin n × Fin n => max ‖vl h q.1 q.2‖ ‖iv (vl h) q.1 q.2‖
    exact ⟨C + 1, fun a b => ⟨((le_max_left _ _).trans (hC (Set.mem_range_self (a, b)))).trans_lt (lt_add_one C),
      ((le_max_right _ _).trans (hC (Set.mem_range_self (a, b)))).trans_lt (lt_add_one C)⟩⟩
  refine ⟨C, ?_⟩
  have hU := U_open.mem_nhds (mem_U h)
  have h1 : ∀ a b, ∀ᶠ y in 𝓝 (vl h), ‖y a b‖ < C := fun a b =>
    ((contDiff_apply_apply ℝ 𝕜 a b (n := ∞)).continuous.norm.continuousAt).eventually_lt continuousAt_const (hC a b).1
  have h2 : ∀ a b, ∀ᶠ y in 𝓝 (vl h), ‖iv y a b‖ < C := fun a b =>
    (((contDiffOn_inverse_entry a b).continuousOn.continuousAt hU).norm).eventually_lt continuousAt_const (hC a b).2
  have h3 := eventually_all.2 fun a => eventually_all.2 fun b => (h1 a b).and (h2 a b)
  filter_upwards [hU, h3] with y hy h4
  exact ⟨hy, fun a b => ⟨(h4 a b).1.le, by rw [unitOf_inv_apply]; exact (h4 a b).2.le⟩⟩

abbrev Q (n : ℕ) := Fin n × Fin n × Bool

def RealMatrixBasis (q : Q n) : Matrix (Fin n) (Fin n) 𝕜 := single q.1 q.2.1 (if q.2.2 then RCLike.I else 1)
def rp (b : Bool) : 𝕜 →L[ℝ] ℝ := if b then RCLike.imCLM else RCLike.reCLM

theorem norm_rp_le (b : Bool) (z : 𝕜) : ‖rp b z‖ ≤ ‖z‖ := by
  cases b
  · simpa [rp] using RCLike.abs_re_le_norm z
  · simpa [rp] using RCLike.abs_im_le_norm z

theorem dec (Z : Matrix (Fin n) (Fin n) 𝕜) : uv Z = ∑ q : Q n, rp q.2.2 (Z q.1 q.2.1) • uv (RealMatrixBasis q : Matrix (Fin n) (Fin n) 𝕜) := by
  ext a b
  have h0 : (∑ q : Q n, rp q.2.2 (Z q.1 q.2.1) • uv (RealMatrixBasis q : Matrix (Fin n) (Fin n) 𝕜)) a b =
      ∑ q : Q n, rp q.2.2 (Z q.1 q.2.1) • (RealMatrixBasis q : Matrix (Fin n) (Fin n) 𝕜) a b := by simp [Finset.sum_apply]
  rw [h0]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, RealMatrixBasis, Matrix.single_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · have := RCLike.re_add_im (Z a b)
    simp only [and_self, if_true, Bool.false_eq_true, if_false, RCLike.real_smul_eq_coe_mul, rp, RCLike.imCLM_apply, RCLike.reCLM_apply, mul_one]
    rw [add_comm]; exact this.symm
  · intro d _ hd; simp [hd]
  · simp
  · intro c _ hc; simp [hc]
  · simp

def el (y : V 𝕜 n) (q : Q n) : V 𝕜 n →L[ℝ] ℂ := Complex.ofRealCLM.comp ((rp q.2.2).comp
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => 𝕜) q.2.1).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → 𝕜) q.1).comp (mulL (Matrix.of y)⁻¹ 1))))

theorem realCoordinateFunctional_apply (y : V 𝕜 n) (q : Q n) (Y : V 𝕜 n) : el y q Y = ((rp q.2.2 (∑ e, iv y q.1 e * Y e q.2.1) : ℝ) : ℂ) := by
  simp only [el, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mulL_apply, Complex.ofRealCLM_apply, mul_one,
    Matrix.mul_apply]
  rfl

theorem el_apply_eq_rp_inv_mul (y : V 𝕜 n) (q : Q n) (Y : V 𝕜 n) : el y q Y = ((rp q.2.2 (((Matrix.of y)⁻¹ * Matrix.of Y) q.1 q.2.1) : ℝ) : ℂ) := by
  rw [realCoordinateFunctional_apply, Matrix.mul_apply]; rfl

theorem norm_el_le₂ (y : V 𝕜 n) (q : Q n) (C : ℝ) (hC : ∀ e, ‖iv y q.1 e‖ ≤ C) : ‖el y q‖ ≤ n * C := by
  have C0 : 0 ≤ n * C := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hC ⟨0, h⟩))
  refine ContinuousLinearMap.opNorm_le_bound _ C0 fun Y => ?_
  rw [realCoordinateFunctional_apply, Complex.norm_real]
  refine (norm_rp_le _ _).trans ((norm_sum_le _ _).trans ?_)
  have : ∀ e ∈ (Finset.univ : Finset (Fin n)), ‖iv y q.1 e * Y e q.2.1‖ ≤ C * ‖Y‖ := fun e _ => by
    rw [norm_mul]
    exact mul_le_mul (hC e) ((norm_le_pi_norm (Y e) q.2.1).trans (norm_le_pi_norm Y e)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC e))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

theorem contDiffOn_el_apply (q : Q n) (Y : V 𝕜 n) : ContDiffOn ℝ ∞ (fun y : V 𝕜 n => el y q Y) (U 𝕜 n) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : V 𝕜 n => ∑ e, iv y q.1 e * Y e q.2.1) (U 𝕜 n) :=
    ContDiffOn.sum fun e _ => (contDiffOn_inverse_entry q.1 e).mul contDiffOn_const
  have h2 := (Complex.ofRealCLM.comp (rp (𝕜 := 𝕜) q.2.2)).contDiff.comp_contDiffOn h1
  refine h2.congr fun y _ => ?_
  rw [realCoordinateFunctional_apply]; rfl

end GeneralLinearForms.Proofs₂.DifferentiationUnderGLIntegral
