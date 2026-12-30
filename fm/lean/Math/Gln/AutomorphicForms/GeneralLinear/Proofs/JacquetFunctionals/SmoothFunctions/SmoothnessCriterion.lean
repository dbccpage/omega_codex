import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.PartialDerivativeInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GeneralLinearSmoothnessCriterion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem ent_le (A : Matrix (Fin n) (Fin n) 𝕜) (H : Mx n 𝕜) (a b : Fin n) :
    ‖(A * Matrix.of H) a b‖ ≤ (∑ a, ∑ c, ‖A a c‖) * ‖H‖ := by
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (le_trans ?_ (Finset.single_le_sum (f := fun a => (∑ c, ‖A a c‖) * ‖H‖) (fun _ _ => by positivity) (Finset.mem_univ a)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (H c) b).trans (norm_le_pi_norm H c)) (norm_nonneg _)

theorem hfd (F : GL (Fin n) 𝕜 → ℂ) (P Q : Fin n → Fin n → GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) (C δ : ℝ) (hδ : 0 < δ)
    (hyp : ∀ y : GL (Fin n) 𝕜, (∀ a b, ‖(y.val - 1) a b‖ ≤ δ) →
      ‖F (g * y) - F g - ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℝ) * P a b g + (RCLike.im ((y.val - 1) a b) : ℝ) * Q a b g)‖
        ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2) :
    HasFDerivAt (ex0 F) (Lam (fun a b => ex0 (P a b)) (fun a b => ex0 (Q a b)) (vl g)) (vl g) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set K : ℝ := ∑ a, ∑ c, ‖(g⁻¹).val a c‖ with hK
  have hK0 : 0 ≤ K := by positivity
  refine (Asymptotics.IsBigO.of_bound (|C| * (n * n * K) ^ 2) ?_).trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  have ev1 : ∀ᶠ H : Mx n 𝕜 in 𝓝 0, vl g + H ∈ U n 𝕜 := by
    have : Tendsto (fun H : Mx n 𝕜 => vl g + H) (𝓝 0) (𝓝 (vl g)) := by
      have hc : Continuous fun H : Mx n 𝕜 => vl g + H := continuous_const.add continuous_id
      have h0 : Tendsto (fun H : Mx n 𝕜 => vl g + H) (𝓝 0) (𝓝 (vl g + 0)) := hc.tendsto 0
      rwa [add_zero] at h0
    exact this.eventually (U_open.mem_nhds (mem_U g))
  have ev2 : ∀ᶠ H : Mx n 𝕜 in 𝓝 0, K * ‖H‖ < δ := by
    have : Tendsto (fun H : Mx n 𝕜 => K * ‖H‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun H : Mx n 𝕜 => K * ‖H‖ := continuous_const.mul continuous_norm
      have h0 : Tendsto (fun H : Mx n 𝕜 => K * ‖H‖) (𝓝 0) (𝓝 (K * ‖(0 : Mx n 𝕜)‖)) := hc.tendsto 0
      rwa [norm_zero, mul_zero] at h0
    exact this.eventually_lt_const hδ
  filter_upwards [ev1, ev2] with H h1 h2
  obtain ⟨g', hg'⟩ := exists_toMatrix_eq_of_mem h1
  have hy : ((g⁻¹ * g').val - 1 : Matrix (Fin n) (Fin n) 𝕜) = (g⁻¹).val * Matrix.of H := by
    have e : g'.val = g.val + Matrix.of H := hg'
    rw [Units.val_mul, e, Matrix.mul_add, ← Units.val_mul, inv_mul_cancel, Units.val_one, add_sub_cancel_left]
  have hent : ∀ a b, ‖((g⁻¹ * g').val - 1) a b‖ ≤ K * ‖H‖ := fun a b => by rw [hy]; exact ent_le _ H a b
  have t := hyp (g⁻¹ * g') fun a b => (hent a b).trans h2.le
  rw [mul_inv_cancel_left] at t
  have hS : ∑ a, ∑ b, ‖((g⁻¹ * g').val - 1) a b‖ ≤ n * n * K * ‖H‖ := by
    have h1 : ∑ a, ∑ b, ‖((g⁻¹ * g').val - 1) a b‖ ≤ ∑ a : Fin n, ∑ b : Fin n, K * ‖H‖ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hS0 : 0 ≤ ∑ a, ∑ b, ‖((g⁻¹ * g').val - 1) a b‖ := by positivity
  have e1 : ex0 F (vl g + H) = F g' := by rw [← hg', extendZero_apply_toMatrix]
  have e2 : Lam (fun a b => ex0 (P a b)) (fun a b => ex0 (Q a b)) (vl g) H
      = ∑ a, ∑ b, ((RCLike.re (((g⁻¹ * g').val - 1) a b) : ℝ) * P a b g + (RCLike.im (((g⁻¹ * g').val - 1) a b) : ℝ) * Q a b g) := by
    rw [Lam_apply, hy, Matrix.coe_units_inv]
    simp only [extendZero_apply_toMatrix]
    rfl
  rw [e1, extendZero_apply_toMatrix, e2]
  calc _ ≤ C * (∑ a, ∑ b, ‖((g⁻¹ * g').val - 1) a b‖) ^ 2 := t
    _ ≤ |C| * (n * n * K * ‖H‖) ^ 2 := mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hS0 hS 2) (by positivity) (abs_nonneg C)
    _ = _ := by rw [norm_pow, norm_norm]; ring

theorem main : SmoothOfTaylorClosedFamily := by
  intro 𝕜 _ n ι F d hI hT
  have hd : ∀ i, ∀ x ∈ U n 𝕜, HasFDerivAt (ex0 (F i)) (Lam (fun a b => ex0 (F (d i (a, b, false)))) (fun a b => ex0 (F (d i (a, b, true)))) x) x := by
    intro i x hx
    obtain ⟨g, rfl⟩ := exists_toMatrix_eq_of_mem hx
    obtain ⟨C, δ, hδ, h⟩ := hT i g
    exact hfd (F i) (fun a b => F (d i (a, b, false))) (fun a b => F (d i (a, b, true))) g C δ hδ h
  have hsm : ∀ i, JacquetFunctionals.Sm (F i) := fun i => (smooth_iff_contDiffOn_extendZero (F i)).2 (contDiffOn_infty.2 fun k => contDiffOn_of_hasFDerivAt_closed_family (fun i => ex0 (F i)) d hd k i)
  intro i
  refine ⟨hsm i, fun p => ?_⟩
  obtain ⟨a0, b0, e⟩ := p
  funext g
  show lie (MonoidHom.id _) (single a0 b0 (if e then RCLike.I else 1)) (F i) g = _
  rw [lie_eq (hsm i), D, (hd i _ (mem_U g)).fderiv, Lam_apply]
  have hm : ((Matrix.of (vl g))⁻¹ * Matrix.of (mulL g.val (single a0 b0 (if e then (RCLike.I : 𝕜) else 1) : Matrix (Fin n) (Fin n) 𝕜)) : Matrix (Fin n) (Fin n) 𝕜)
      = single a0 b0 (if e then (RCLike.I : 𝕜) else 1) := by
    show (g.val)⁻¹ * (g.val * _) = _
    rw [← Matrix.coe_units_inv, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rfl
  rw [hm, Finset.sum_eq_single a0 (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]) (by simp),
    Finset.sum_eq_single b0 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [Matrix.single_apply_same, extendZero_apply_toMatrix]
  cases e with
  | false => simp
  | true =>
    simp only [if_true, RCLike.I_re, Complex.ofReal_zero, zero_mul, zero_add]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
    · rw [hI h0 i a0 b0]; simp
    · rw [h1]; simp

end GeneralLinearForms.Proofs₂.GeneralLinearSmoothnessCriterion
