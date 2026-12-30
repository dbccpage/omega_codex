import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpKernels

open Complex Matrix RamanujanSelberg Topology
open scoped Classical ContDiff

namespace GeneralLinearForms.Proofs₂.CompactSupport₂
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : BumpIsDifferentiableKernel := by
  intro 𝕜 _ n β hβ
  obtain ⟨⟨hc, hcs, hts⟩, hsm, _, _, _⟩ := hβ
  have hex : ex0 (fun x : GL (Fin n) 𝕜 => (β x.val : ℂ)) = fun x : Mx n 𝕜 => (β x : ℂ) := by
    funext x
    unfold ex0
    split_ifs with h
    · rfl
    · exact (image_eq_zero_of_notMem_tsupport fun hx => h (hts hx)).symm
  set K := tsupport fun x : Mx n 𝕜 => (β x : ℂ) with hK
  have hKc : IsCompact K := hcs
  have hdet : ∀ x ∈ K, (of x).det ≠ 0 := fun x hx => ((Matrix.isUnit_iff_isUnit_det _).1 (hts hx)).ne_zero
  have hci : ContinuousOn (fun x : Mx n 𝕜 => (fun a b => ((of x)⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b : Mx n 𝕜)) K := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    have e : (fun x : Mx n 𝕜 => ((of x)⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b) = fun x => ((of x).det)⁻¹ * (of x).adjugate a b := by
      funext x
      simp [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply]
    rw [e]
    have hof : Continuous fun x : Mx n 𝕜 => (of x : Matrix (Fin n) (Fin n) 𝕜) := continuous_id
    refine (hof.matrix_det.continuousOn.inv₀ hdet).mul ?_
    exact ((continuous_apply_apply a b).comp hof.matrix_adjugate).continuousOn
  obtain ⟨C₁, hC₁⟩ := hKc.exists_bound_of_continuousOn (f := fun x : Mx n 𝕜 => x) continuousOn_id
  obtain ⟨C₂, hC₂⟩ := hKc.exists_bound_of_continuousOn hci
  refine ⟨max C₁ C₂, fun ρ' hρ N => ⟨?_, ?_, fun x hx a b => ?_⟩⟩
  · rw [hex]; exact ⟨hc, hcs, hts⟩
  · rw [hex]
    exact Complex.ofRealCLM.contDiff.comp (hsm.of_le (by exact_mod_cast le_top))
  · have hxK : (x.val : Mx n 𝕜) ∈ K := subset_tsupport _ hx
    constructor
    · have h1 : ‖(fun a b => x.val a b : Mx n 𝕜)‖ ≤ C₁ := hC₁ _ hxK
      calc ‖x.val a b‖ ≤ ‖(fun b => x.val a b : Fin n → 𝕜)‖ := norm_le_pi_norm (fun b => x.val a b : Fin n → 𝕜) b
        _ ≤ ‖(fun a b => x.val a b : Mx n 𝕜)‖ := norm_le_pi_norm (fun a b => x.val a b : Mx n 𝕜) a
        _ ≤ C₁ := h1
        _ ≤ ρ' := (le_max_left _ _).trans hρ
    · have h2 := hC₂ _ hxK
      have e2 : x.inv a b = ((of (x.val : Mx n 𝕜))⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b := by
        have : (x.inv : Matrix (Fin n) (Fin n) 𝕜) = (x.val)⁻¹ := Matrix.coe_units_inv x
        rw [this]; rfl
      rw [e2]
      calc ‖((of (x.val : Mx n 𝕜))⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b‖
          ≤ ‖(fun b => ((of (x.val : Mx n 𝕜))⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b)‖ := norm_le_pi_norm (fun b => ((of (x.val : Mx n 𝕜))⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b) b
        _ ≤ ‖(fun a b => ((of (x.val : Mx n 𝕜))⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b : Mx n 𝕜)‖ := norm_le_pi_norm (fun a b => ((of (x.val : Mx n 𝕜))⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a b : Mx n 𝕜) a
        _ ≤ C₂ := h2
        _ ≤ ρ' := (le_max_right _ _).trans hρ

end GeneralLinearForms.Proofs₂.CompactSupport₂
