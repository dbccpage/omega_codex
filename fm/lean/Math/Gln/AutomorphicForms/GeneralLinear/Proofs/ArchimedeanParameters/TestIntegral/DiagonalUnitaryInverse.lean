import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.LowerBlockContinuity

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r : ℕ}

theorem uni_inv {y : GL (Fin N) 𝕜} (hy : Uni y) : Uni y⁻¹ := by
  have hb : y.val.BlockTriangular id := fun i j hji => by
    exact (hy i j hji.le).trans (if_neg (ne_of_gt hji))
  let _ := y.invertible
  have hbi : (y.val⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hb
  have hv : y.inv = y.val⁻¹ := coe_units_inv y
  have hd : ∀ j, y.inv j j = 1 := by
    intro j
    have h1 := congrFun (congrFun y.inv_val j) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h1
    · rw [hy j j le_rfl, if_pos rfl, mul_one, one_apply_eq] at h1; exact h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hv, hbi hk, zero_mul]
      · rw [hb hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  intro a b hab
  show y.inv a b = _
  rcases eq_or_lt_of_le hab with h | h
  · subst h; rw [hd, if_pos rfl]
  · rw [hv, hbi h, if_neg h.ne']

theorem abs_sum_norm_sq_sub_one_le (B : Matrix (Fin r) (Fin r) 𝕜) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hB : ∀ a b, ‖(B - 1) a b‖ ≤ e) (i : Fin r) : |∑ j, ‖B j i‖ ^ 2 - 1| ≤ (3 + r) * e := by
  have h1 : ∑ j, ‖B j i‖ ^ 2 = ‖B i i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h2 : |‖B i i‖ - 1| ≤ e := by
    have := hB i i
    rw [Matrix.sub_apply, one_apply_eq] at this
    calc _ = |‖B i i‖ - ‖(1 : 𝕜)‖| := by simp
      _ ≤ ‖B i i - 1‖ := abs_norm_sub_norm_le _ _
      _ ≤ e := this
  have h3 : ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 ≤ r * e := by
    calc _ ≤ ∑ j ∈ Finset.univ.erase i, e := Finset.sum_le_sum fun j hj => by
          have := hB j i
          rw [Matrix.sub_apply, one_apply_ne (Finset.mem_erase.1 hj).1, sub_zero] at this
          nlinarith [norm_nonneg (B j i)]
      _ ≤ ∑ j : Fin r, e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => he
      _ = r * e := by simp
  have h4 : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h0 : (0 : ℝ) ≤ r * e := by positivity
  obtain ⟨h5, h6⟩ := abs_le.1 h2
  have hy1 : ‖B i i‖ ^ 2 ≤ 1 + 3 * e := by nlinarith [norm_nonneg (B i i)]
  have hy2 : 1 - 2 * e ≤ ‖B i i‖ ^ 2 := by nlinarith [norm_nonneg (B i i)]
  rw [h1, abs_le]; constructor <;> nlinarith

theorem xinv {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (t : Fin r → 𝕜ˣ) (a b : Fin r) :
    (dg t * o).inv a b = star (o.val b a) * ((t b).val)⁻¹ := by
  have h1 : (dg t * o).inv = o.valᴴ * (diagonal fun i => ((t i)⁻¹ : 𝕜ˣ).val) := by
    rw [Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul, Units.inv_eq_of_mul_eq_one_right ho]; rfl
  rw [h1, Matrix.mul_diagonal, conjTranspose_apply, Units.val_inv_eq_inv_val]

theorem xval (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜ˣ) (a b : Fin r) :
    (dg t * o).val a b = (t a).val * o.val a b := by
  rw [Units.val_mul]; show ((diagonal fun i => (t i).val) * o.val) a b = _
  rw [Matrix.diagonal_mul]

theorem o_row {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (b c : Fin r) :
    ∑ a, o.val b a * star (o.val c a) = if b = c then 1 else 0 := by
  have := congrFun (congrFun ho b) c
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [conjTranspose_apply] using this

theorem o_row' {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (b : Fin r) : ∑ a, ‖o.val b a‖ ^ 2 = 1 := by
  have := o_row ho b b
  simp only [RCLike.star_def, RCLike.mul_conj, if_true] at this
  exact_mod_cast this

theorem x_orth {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (t : Fin r → 𝕜ˣ) (b c : Fin r) (hbc : b ≠ c) :
    ∑ a, (dg t * o).inv a b * star ((dg t * o).inv a c) = 0 := by
  have : ∀ a, (dg t * o).inv a b * star ((dg t * o).inv a c)
      = ((t b).val)⁻¹ * star ((t c).val)⁻¹ * (o.val c a * star (o.val b a)) := by
    intro a; rw [xinv ho, xinv ho, star_mul', star_star]; ring
  rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, o_row ho, if_neg hbc.symm, mul_zero]

theorem x_q {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (t : Fin r → 𝕜ˣ) (b : Fin r) :
    ∑ a, ‖(dg t * o).inv a b‖ ^ 2 = (‖(t b).val‖ ^ 2)⁻¹ := by
  have : ∀ a, ‖(dg t * o).inv a b‖ ^ 2 = ‖o.val b a‖ ^ 2 * (‖(t b).val‖ ^ 2)⁻¹ := by
    intro a; rw [xinv ho, norm_mul, norm_star, norm_inv, mul_pow, inv_pow]
  rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_mul, o_row' ho, one_mul]

theorem diagonal_mul_unitary_eq_norm_sq_mul_star_inv {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (t : Fin r → 𝕜ˣ) (a b : Fin r) :
    (dg t * o).val b a = ((‖(t b).val‖ ^ 2 : ℝ) : 𝕜) * star ((dg t * o).inv a b) := by
  have h0 : (t b).val ≠ 0 := (t b).ne_zero
  have h1 : star (t b).val ≠ 0 := star_ne_zero.2 h0
  have h2 : ((‖(t b).val‖ ^ 2 : ℝ) : 𝕜) = (t b).val * star (t b).val := by
    rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  rw [xval, xinv ho, star_mul', star_star, star_inv₀, h2]
  field_simp

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
