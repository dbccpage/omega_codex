import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Main

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffRealPlace
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.ParameterTestIntegral
variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

theorem inverse_estimate_near_identity {T e k : ℝ} {z w d : 𝕜} (hT : 1 / 2 ≤ T) (hTk : |T - 1| ≤ k) (hd : star d = d) (hd1 : ‖d‖ ≤ 1)
    (hz : z = (T : 𝕜) * star w) (hze : ‖z - d‖ ≤ e) : ‖w - d‖ ≤ 2 * (e + k) := by
  have key : (T : 𝕜) * (w - d) = star (z - d) - ((T - 1 : ℝ) : 𝕜) * d := by
    rw [hz, star_sub, star_mul, star_star, hd]
    have : star (T : 𝕜) = T := RCLike.conj_ofReal T
    rw [this]; push_cast; ring
  have h1 := congrArg norm key
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by linarith)] at h1
  have h2 : ‖star (z - d) - ((T - 1 : ℝ) : 𝕜) * d‖ ≤ e + k := by
    refine (norm_sub_le _ _).trans (add_le_add (by rwa [norm_star]) ?_)
    rw [norm_mul, RCLike.norm_ofReal]
    calc |T - 1| * ‖d‖ ≤ |T - 1| * 1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
      _ ≤ k := by rw [mul_one]; exact hTk
  have h3 := norm_nonneg (w - d)
  nlinarith

theorem row_q {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (t : Fin r → 𝕜ˣ) (b : Fin r) :
    ∑ a, ‖(dg t * o).val b a‖ ^ 2 = ‖(t b).val‖ ^ 2 := by
  simp only [xval, norm_mul, mul_pow]
  rw [← Finset.mul_sum, o_row' ho, mul_one]

theorem row_orth {o : GL (Fin r) 𝕜} (ho : IsUnitaryGL o) (t : Fin r → 𝕜ˣ) (b c : Fin r) (hbc : b ≠ c) :
    ∑ a, (dg t * o).val b a * star ((dg t * o).val c a) = 0 := by
  have : ∀ a, (dg t * o).val b a * star ((dg t * o).val c a)
      = ((t b).val * star (t c).val) * (o.val b a * star (o.val c a)) := by
    intro a; rw [xval, xval, star_mul']; ring
  simp only [this]
  rw [← Finset.mul_sum, o_row ho, if_neg hbc, mul_zero]

theorem support_near_identity_bounds (r : ℕ) (η : ℝ) (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : Fin r → 𝕜ˣ) (o u σ : GL (Fin r) 𝕜),
    IsUnitaryGL o → Uni u → (∀ i j, ‖(σ.val - 1) i j‖ ≤ ε) → dg t * o = u * σ →
    (∀ a b, ‖(u.val - 1) a b‖ ≤ η) ∧ (∀ a b, ‖((dg t * o).inv - 1) a b‖ ≤ η) ∧
    (∀ a b, ‖((dg t * o).val - 1) a b‖ ≤ η) ∧ ∀ i, 1 / 2 ≤ ‖(t i).val‖ ∧ ‖(t i).val‖ ≤ 2 := by
  have hr : (0 : ℝ) < 8 + 2 * r := by positivity
  set e : ℝ := min 1 η / (8 + 2 * r) with he
  have he0 : 0 < e := div_pos (lt_min one_pos hη) hr
  have hm : e * (8 + 2 * r) = min 1 η := div_mul_cancel₀ _ hr.ne'
  have hm1 : e * (8 + 2 * r) ≤ 1 := hm.trans_le (min_le_left _ _)
  have hm2 : e * (8 + 2 * r) ≤ η := hm.trans_le (min_le_right _ _)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hre : 0 ≤ e * r := mul_nonneg he0.le hr0
  have he1 : e ≤ 1 := by nlinarith
  have heη : e ≤ η := by nlinarith
  obtain ⟨ε, hε, H⟩ := near (𝕜 := 𝕜) r e he0
  refine ⟨ε, hε, fun t o u σ ho hu hσ hl => ?_⟩
  obtain ⟨k1, k2⟩ := H (fun _ => True) (fun _ _ _ _ => trivial) u.val (u⁻¹).val (dg t * o).val σ.val hu (uni_inv hu)
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (fun a b h => absurd trivial h)
    (fun a b _ _ hab => row_orth ho t a b hab) (by rw [hl, Units.val_mul]) hσ
  have hT : ∀ i, |‖(t i).val‖ ^ 2 - 1| ≤ (3 + r) * e := by
    intro i
    have := abs_sum_norm_sq_sub_one_le ((dg t * o).val)ᵀ e he0.le he1 (fun a b => by
      have := k2 b a
      rw [Matrix.sub_apply, Matrix.one_apply] at this ⊢
      rw [Matrix.transpose_apply]; simpa [eq_comm] using this) i
    simp only [Matrix.transpose_apply] at this
    rwa [row_q ho] at this
  have hk : (3 + r) * e ≤ 1 / 2 := by nlinarith
  have hT2 : ∀ i, 1 / 2 ≤ ‖(t i).val‖ ^ 2 ∧ ‖(t i).val‖ ^ 2 ≤ 3 / 2 := fun i => by
    have := abs_le.1 ((hT i).trans hk); constructor <;> linarith [this.1, this.2]
  refine ⟨fun a b => (k1 a b).trans heη, fun a b => ?_, fun a b => (k2 a b).trans heη, fun i => ?_⟩
  · rw [Matrix.sub_apply, Matrix.one_apply]
    have h1 := k2 b a
    rw [Matrix.sub_apply, Matrix.one_apply] at h1
    have h2 : ‖(dg t * o).val b a - (if a = b then 1 else 0)‖ ≤ e := by simpa [eq_comm] using h1
    refine (inverse_estimate_near_identity (hT2 b).1 (hT b) (by split_ifs <;> simp) (by split_ifs <;> simp) (diagonal_mul_unitary_eq_norm_sq_mul_star_inv ho t a b) h2).trans ?_
    nlinarith
  · have := norm_nonneg (t i).val
    constructor <;> nlinarith [(hT2 i).1, (hT2 i).2]

end GeneralLinearForms.Proofs₂.CutoffRealPlace
