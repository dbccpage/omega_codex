import Mathlib

open Filter Complex Matrix MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound

def cl (t : ℝ) : ℝ := max (-(1 / 2)) (min t (3 / 2))
theorem cl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
theorem cl_abs (t : ℝ) : |cl t| ≤ 3 / 2 := by
  unfold cl
  rw [abs_le]
  constructor
  · linarith [le_max_left (-(1 / 2) : ℝ) (min t (3 / 2))]
  · exact max_le (by norm_num) (min_le_right _ _)
theorem cl_eq {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 3 / 2) : cl t = t := by
  unfold cl; rw [min_eq_left h2, max_eq_right h1]
theorem cl_ev {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∀ᶠ u in 𝓝 s, cl u = u := by
  filter_upwards [Icc_mem_nhds (a := -(1 / 2)) (b := 3 / 2) (by linarith [hs.1]) (by linarith [hs.2])] with u hu
  exact cl_eq hu.1 hu.2

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ}

theorem det_ne (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) {s : ℝ} (hs : |s| ≤ 3 / 2) : (1 + s • A).det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (hA k k)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact k.elim0)
  have hd : δ ≤ 1 / 4 := le_trans (by nlinarith) hδ
  have hsA : ∀ a b, |s * A a b| ≤ 3 / 2 * δ := fun a b => by
    rw [abs_mul]; exact mul_le_mul hs (hA a b) (abs_nonneg _) (by norm_num)
  have h1 : ∑ j ∈ Finset.univ.erase k, ‖(1 + s • A) k j‖ ≤ n * (3 / 2 * δ) := by
    calc ∑ j ∈ Finset.univ.erase k, ‖(1 + s • A) k j‖ ≤ ∑ j ∈ Finset.univ.erase k, 3 / 2 * δ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Matrix.add_apply, Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, zero_add, Matrix.smul_apply, smul_eq_mul,
            Real.norm_eq_abs]
          exact hsA k j
      _ ≤ ∑ _j : Fin n, 3 / 2 * δ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = n * (3 / 2 * δ) := by simp
  have h2 : 1 - 3 / 2 * δ ≤ ‖(1 + s • A) k k‖ := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have := abs_le.1 (hsA k k)
    exact le_trans (by linarith [this.1]) (le_abs_self _)
  nlinarith

theorem inv_bd (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) {s : ℝ} (hs : |s| ≤ 3 / 2) (w : Matrix (Fin n) (Fin n) ℝ)
    (hw : w * (1 + s • A) = 1) (a b : Fin n) : |w a b| ≤ 2 := by
  have : Nonempty (Fin n × Fin n) := ⟨(a, b)⟩
  obtain ⟨⟨a0, b0⟩, hmax⟩ := Finite.exists_max fun p : Fin n × Fin n => |w p.1 p.2|
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (hA a b)
  have e : w = 1 - w * (s • A) := by rw [← hw]; noncomm_ring
  have hsA : ∀ a b, |s * A a b| ≤ 3 / 2 * δ := fun a b => by
    rw [abs_mul]; exact mul_le_mul hs (hA a b) (abs_nonneg _) (by norm_num)
  have h1 : |(w * (s • A)) a0 b0| ≤ n * (|w a0 b0| * (3 / 2 * δ)) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c, |w a0 c * (s • A) c b0| ≤ ∑ _c : Fin n, |w a0 b0| * (3 / 2 * δ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul, Matrix.smul_apply, smul_eq_mul]
          exact mul_le_mul (hmax (a0, c)) (hsA c b0) (abs_nonneg _) (abs_nonneg _)
      _ = _ := by simp
  have h2 : |w a0 b0| ≤ 1 + |(w * (s • A)) a0 b0| := by
    have : w a0 b0 = (1 : Matrix (Fin n) (Fin n) ℝ) a0 b0 - (w * (s • A)) a0 b0 := by
      conv_lhs => rw [e]
      rfl
    rw [this]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    by_cases h : a0 = b0
    · rw [h, Matrix.one_apply_eq, abs_one]
    · rw [Matrix.one_apply_ne h, abs_zero]; exact zero_le_one
  have h3 := hmax (a, b)
  have h4 : (n : ℝ) * (|w a0 b0| * (3 / 2 * δ)) = (n * δ) * (3 / 2 * |w a0 b0|) := by ring
  have h5 : (n * δ) * (3 / 2 * |w a0 b0|) ≤ 1 / 4 * (3 / 2 * |w a0 b0|) := mul_le_mul_of_nonneg_right hδ (by positivity)
  simp only at h3
  linarith

theorem mul_bd (hA : ∀ a b, |A a b| ≤ δ) (w : Matrix (Fin n) (Fin n) ℝ) (hw : ∀ a b, |w a b| ≤ 2) (a b : Fin n) :
    |(w * A) a b| ≤ 2 * n * δ := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c, |w a c * A c b| ≤ ∑ _c : Fin n, 2 * δ := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hw a c) (hA c b) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

def clampedLinearPath (t : ℝ) : GL (Fin n) ℝ := if h : (1 + cl t • A).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1

theorem zz_val_eq_one_add_cl_smul (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) (t : ℝ) : (clampedLinearPath A t).val = 1 + cl t • A := by
  unfold clampedLinearPath; rw [dif_pos (det_ne A hA hδ (cl_abs t))]; rfl

theorem continuous_zz₃ (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) : Continuous (clampedLinearPath A) := by
  have hv : Continuous fun t : ℝ => (1 + cl t • A : Matrix (Fin n) (Fin n) ℝ) := continuous_const.add (cl_cont.smul continuous_const)
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ clampedLinearPath A) = fun t : ℝ => (1 + cl t • A : Matrix (Fin n) (Fin n) ℝ) := funext fun t => zz_val_eq_one_add_cl_smul A hA hδ t
    rw [this]; exact hv
  · have : (fun t => ((clampedLinearPath A t)⁻¹ : GL (Fin n) ℝ).val) = fun t : ℝ => (1 + cl t • A).det⁻¹ • (1 + cl t • A).adjugate := funext fun t => by
      rw [Matrix.coe_units_inv, zz_val_eq_one_add_cl_smul A hA hδ t, Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact (hv.matrix_det.inv₀ fun t => det_ne A hA hδ (cl_abs t)).smul hv.matrix_adjugate

theorem abs_zz_inv_mul_apply_le (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) (t : ℝ) (a b : Fin n) : |((clampedLinearPath A t).inv * A) a b| ≤ 2 * n * δ := by
  refine mul_bd A hA _ (inv_bd A hA hδ (cl_abs t) _ ?_) a b
  rw [← zz_val_eq_one_add_cl_smul A hA hδ t]; exact (clampedLinearPath A t).inv_val

theorem eventually_zz_val_eq_add_smul (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ u in 𝓝 s, (clampedLinearPath A u).val = (clampedLinearPath A s).val + (u - s) • A := by
  filter_upwards [cl_ev hs] with u hu
  rw [zz_val_eq_one_add_cl_smul A hA hδ, zz_val_eq_one_add_cl_smul A hA hδ, hu, cl_eq (by linarith [hs.1]) (by linarith [hs.2]), sub_smul]; abel

theorem zz_zero_eq_one_of_abs_le (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) : clampedLinearPath A 0 = 1 := by
  refine Units.ext ?_
  rw [zz_val_eq_one_add_cl_smul A hA hδ, cl_eq (by norm_num) (by norm_num)]; simp

theorem zz_one_eq_of_eq_sub_one (hA : ∀ a b, |A a b| ≤ δ) (hδ : n * δ ≤ 1 / 4) (h : GL (Fin n) ℝ) (e : A = h.val - 1) : clampedLinearPath A 1 = h := by
  refine Units.ext ?_
  rw [zz_val_eq_one_add_cl_smul A hA hδ, cl_eq (by norm_num) (by norm_num), e]; simp

end GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound
