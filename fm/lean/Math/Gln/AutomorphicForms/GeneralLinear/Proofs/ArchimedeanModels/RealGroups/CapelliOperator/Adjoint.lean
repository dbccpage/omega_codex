import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.SupportLemmas

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliOperatorAdjoint
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.MatrixDerivatives

theorem main : PartialDerivativeRulesOnGroup → DetCharacterShiftsDiagonalOperators → TwistedCapelliIdentityOnGroup → ArchimedeanModels.DetDerivIntegrationByParts → CapelliOperatorTranspose := by
  intro _ hch hA hI 𝕜 _ _ _ μ n κ u hμ hκ hκs
  have R : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules := GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main
  replace R := R 𝕜
  have hadd : ∀ (x y : CharacterEntry) (t : 𝕜ˣ), ch (x + y) t = ch x t * ch y t := R.2.2.2.2.1
  have hne : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ch x t ≠ 0 := fun x t => ((R.2.2.2.1 x).2.2 t t).2.1
  have hneg : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ch (-x) t = (ch x t)⁻¹ := fun x t => ((R.2.2.2.1 x).2.2 t t).2.2.2.1
  set x : CharacterEntry := (0, u - ((n : ℂ) - 1) / 2) with hx
  have hu : rA 𝕜 x + ((n : ℂ) - 1) / 2 = u := by simp [rA, hx]
  set y : CharacterEntry := e1 𝕜 + -x + -(0, (n : ℂ)) with hy
  set w : CharacterEntry := x + (0, (n : ℂ)) with hw
  set K := tsupport κ with hKd
  have hK : IsCompact K := hκ.2.1
  have hKU : K ⊆ U n 𝕜 := fun z hz => ((Matrix.isUnit_iff_isUnit_det _).1 (hκ.2.2 hz)).ne_zero
  set B : GL (Fin n) 𝕜 → ℂ := fun g => κ (vl g) * ch y (dt g) with hB
  have hBs : Sm B := smoothGL_mul_of_smooth (smooth_of_contDiffOn (fun _ => rfl) hκs.contDiffOn) (hch 𝕜 n y).1
  have hBo : Off K B := fun g hg => by rw [hB]; simp only; rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]
  obtain ⟨hβc, hβs⟩ := glob hBs hK hKU hBo
  have hβ : (fun g : GL (Fin n) 𝕜 => ex0 B g.val) = B := funext fun g => extendZero_apply_toMatrix B g
  set C : GL (Fin n) 𝕜 → ℂ := fun g => (-1) ^ n * partialDerivDet B g * ch w (dt g) with hC
  have hCs : Sm C := smoothGL_mul_of_smooth (smoothGL_mul_of_smooth (smooth_of_contDiffOn (Ψ := fun _ => (-1) ^ n) (fun _ => rfl) contDiffOn_const) (Sm_pdet_of_Sm hBs)) (hch 𝕜 n w).1
  have hCo : Off K C := fun g hg => by rw [hC]; simp only; rw [Off_pdet_of_isClosed hK.isClosed hBo hBs g hg]; ring
  obtain ⟨hCc, hCd⟩ := glob hCs hK hKU hCo
  refine ⟨ex0 C, hCc, hCd, fun f hf => ?_⟩
  have hF : Sm (fun g => ch x (dt g) * f g) := smoothGL_mul_of_smooth (hch 𝕜 n x).1 hf
  have h1 := hI 𝕜 μ n (ex0 B) _ hμ hβc hβs hF
  rw [hβ] at h1
  have hmd : ∀ g : GL (Fin n) 𝕜, ((md g.val.det : ℝ) : ℂ) ^ n = ch ((0, (n : ℂ)) : CharacterEntry) (dt g) := fun g => (ch_zero_natCast_eq_md_pow (dt g)).symm
  have e1' : ∀ g : GL (Fin n) 𝕜, cc g.val.det = ch (e1 𝕜) (dt g) := fun g => (GeneralLinearForms.Proofs₂.MellinTransformRecursion.character_basicParameter_eq (dt g)).symm
  rw [groupIntegral_eq_integral_extendByZero, groupIntegral_eq_integral_extendByZero]
  have L : (fun g : GL (Fin n) 𝕜 => κ g.val * capelli (MonoidHom.id _) u f g / md g.val.det ^ n) =
      fun g => ex0 B g.val * partialDerivDet (fun y => ch x (dt y) * f y) g := by
    funext g
    have h2 := hA 𝕜 n f x g hf
    rw [hu, e1'] at h2
    have e3 : capelli (MonoidHom.id _) u f g = ch (e1 𝕜) (dt g) * partialDerivDet (fun y => ch x (dt y) * f y) g * (ch x (dt g))⁻¹ := by
      rw [← h2, mul_assoc, mul_inv_cancel₀ (hne _ _), mul_one]
    rw [show ex0 B g.val = B g from extendZero_apply_toMatrix B g, hB, hmd, e3]
    simp only [hy, hadd, hneg]
    show κ g.val * _ / _ = κ g.val * _ * _
    rw [div_eq_mul_inv]; ring
  have Rr : (fun g : GL (Fin n) 𝕜 => ex0 C g.val * f g / md g.val.det ^ n) =
      fun g => (-1) ^ n * (partialDerivDet B g * (ch x (dt g) * f g)) := by
    funext g
    rw [show ex0 C g.val = C g from extendZero_apply_toMatrix C g, hC, hmd]
    simp only [hw, hadd]
    field_simp [hne]
  rw [L, Rr]
  have e4 : ex0 (fun g : GL (Fin n) 𝕜 => (-1) ^ n * (partialDerivDet B g * (ch x (dt g) * f g))) =
      fun z => (-1) ^ n * ex0 (fun g : GL (Fin n) 𝕜 => partialDerivDet B g * (ch x (dt g) * f g)) z := by
    ext z; by_cases h : IsUnit (Matrix.of z) <;> simp [ex0, h]
  rw [e4, integral_const_mul, h1, ← mul_assoc, ← mul_pow]
  simp

end GeneralLinearForms.Proofs₂.CapelliOperatorAdjoint
