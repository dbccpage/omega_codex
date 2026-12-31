import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarRightInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; positivity
lemma modulus_map_inv (x : 𝕜) : md x⁻¹ = (md x)⁻¹ := by unfold md; rw [norm_inv, inv_pow]

def rm (x : GL (Fin n) 𝕜) : Mx n 𝕜 ≃ₜ Mx n 𝕜 where
  toFun c := of.symm (of c * x.val)
  invFun c := of.symm (of c * x⁻¹.val)
  left_inv c := by
    show of.symm (of c * x.val * x⁻¹.val) = c
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]; rfl
  right_inv c := by
    show of.symm (of c * x⁻¹.val * x.val) = c
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]; rfl
  continuous_toFun := by
    show Continuous fun c : Matrix (Fin n) (Fin n) 𝕜 => c * x.val
    fun_prop
  continuous_invFun := by
    show Continuous fun c : Matrix (Fin n) (Fin n) 𝕜 => c * x⁻¹.val
    fun_prop

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem f1_eq (hl : GeneralLinearForms.ArchimedeanRankinSelberg.St_lin) [hμ : μ.IsAddHaarMeasure] (Ψ : Mx n 𝕜 → ℂ) (x : GL (Fin n) 𝕜) :
    f1 μ Ψ x = (((md x.val.det)⁻¹ ^ n : ℝ) : ℂ) * MatrixFourierTransform₂ μ Ψ x⁻¹.val := by
  have h1 := (hl 𝕜 μ hμ n n).2.2.2 x
  have h2 := (rm x).measurableEmbedding.integral_map (μ := muM μ n n) (fun z => Ψ z * ek (of z * of x⁻¹.val).trace)
  have h3 : (muM μ n n).map (rm x) = ENNReal.ofReal ((md x.val.det)⁻¹ ^ n) • muM μ n n := h1
  rw [h3, integral_smul_measure] at h2
  have hp : 0 ≤ (md x.val.det)⁻¹ ^ n := by unfold md; positivity
  rw [ENNReal.toReal_ofReal hp, Complex.real_smul] at h2
  unfold f1 MatrixFourierTransform₂
  rw [h2]
  congr 1; funext c
  show Ψ (of.symm (of c * x.val)) * ek (of c).trace = Ψ (of.symm (of c * x.val)) * ek (of c * x.val * x⁻¹.val).trace
  rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem pt (hl : GeneralLinearForms.ArchimedeanRankinSelberg.St_lin) [hμ : μ.IsAddHaarMeasure] (Ψ : Mx n 𝕜 → ℂ) (W : GL (Fin n) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (x : GL (Fin n) 𝕜) :
    MatrixFourierTransform₂ μ Ψ x⁻¹.val * W x⁻¹⁻¹ * k (a / dt x⁻¹) * (md (dt x⁻¹).val ^ (((n : ℝ) + 1) / 2) : ℝ) =
      W x * k (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * f1 μ Ψ x := by
  have hd : dt x⁻¹ = (dt x)⁻¹ := map_inv _ x
  have hv : x.val.det = (dt x).val := rfl
  have hp : 0 < md (dt x).val := md_pos (dt x).ne_zero
  rw [f1_eq μ hl, hd, inv_inv, div_inv_eq_mul, Units.val_inv_eq_inv_val, modulus_map_inv, hv]
  have e : (md (dt x).val)⁻¹ ^ (((n : ℝ) + 1) / 2) = md (dt x).val ^ (((n : ℝ) - 1) / 2) * (md (dt x).val)⁻¹ ^ n := by
    rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
    congr 1; ring
  rw [e]; push_cast; ring

theorem main : ModulusCharacterKernelRules → GeneralLinearForms.ArchimedeanRankinSelberg.St_lin → St_hg → GeneralLinearForms.ArchimedeanWhittakerIntegrals.St_r1 := by
  intro _ hl hg 𝕜 _ _ _ μ hμ n Ψ W k a
  obtain ⟨ν, _, _, hi, hF⟩ := hg 𝕜 μ hμ n
  have e : (fun x : GL (Fin n) 𝕜 => W x * k (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * f1 μ Ψ x) =
      fun x => (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * W y⁻¹ * k (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) x⁻¹ := by
    funext x; exact (pt μ hl Ψ W k a x).symm
  rw [e]
  constructor
  · rw [(hF _).2, (hF _).2]; exact (integral_inv_eq_self _ ν).symm
  · rw [(hF _).1, (hF _).1]
    constructor
    · intro h; exact h.comp_inv
    · intro h; simpa using h.comp_inv

end GeneralLinearForms.Proofs₂.HaarRightInvariance
