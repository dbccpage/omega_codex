import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
set_option autoImplicit false
open NumberField Complex
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters

theorem end_one (f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) (v : Fin 1 → ℂ) : f v = LinearMap.trace ℂ _ f • v := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 1)), Matrix.trace_fin_one, LinearMap.toMatrix_apply]
  have hv : v = v 0 • Pi.single 0 1 := by ext i; fin_cases i; simp
  rw [hv, map_smul]
  ext i; fin_cases i; simp [mul_comm]

def quaternionJ₂ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
def jw : Quaternion ℝ := ⟨0, 0, -1, 0⟩
@[simp] theorem jv_re_eq_zero : quaternionJ₂.re = 0 := rfl
@[simp] theorem jv_imI_eq_zero : quaternionJ₂.imI = 0 := rfl
@[simp] theorem jv_imJ_eq_one : quaternionJ₂.imJ = 1 := rfl
@[simp] theorem jv_imK_eq_zero : quaternionJ₂.imK = 0 := rfl
@[simp] theorem jw_re_eq_zero : jw.re = 0 := rfl
@[simp] theorem jw_imI_eq_zero : jw.imI = 0 := rfl
@[simp] theorem jw_imJ_eq_neg_one : jw.imJ = -1 := rfl
@[simp] theorem jw_imK_eq_zero : jw.imK = 0 := rfl
def jq : (Quaternion ℝ)ˣ := ⟨quaternionJ₂, jw, by ext <;> simp <;> rfl, by ext <;> simp <;> rfl⟩

theorem jq_val_eq_jv : (jq : (Quaternion ℝ)ˣ).val = quaternionJ₂ := rfl
theorem coe_jq_inv_eq_jw : ((jq⁻¹ : (Quaternion ℝ)ˣ) : Quaternion ℝ) = jw := rfl

theorem jq_mem_weilGroup {F : Type} [Field F] (τ : F →+* ℂ) (hτ : ∀ y, (τ y).im = 0) : jq ∈ ArchimedeanLanglandsParameter.W τ := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · show ∀ h, h ∈ _ ↔ jq * h * jq⁻¹ ∈ _
    intro h
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨(starRingEnd ℂ) z, ?_⟩
      rw [Units.val_mul, Units.val_mul, hz, jq_val_eq_jv, coe_jq_inv_eq_jw]
      ext <;> simp
    · rintro ⟨z, hz⟩
      refine ⟨(starRingEnd ℂ) z, ?_⟩
      have e : h = jq⁻¹ * (jq * h * jq⁻¹) * jq := by group
      rw [e, Units.val_mul, Units.val_mul, hz, jq_val_eq_jv, coe_jq_inv_eq_jw]
      ext <;> simp
  · rw [Subgroup.mem_centralizer_iff]
    rintro h ⟨y, hy⟩
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hy, jq_val_eq_jv]
    ext <;> simp [hτ y]

theorem isR_sign_of_class {F : Type} [Field F] {τ : F →+* ℂ} (hτ : ∀ y, (τ y).im = 0)
    (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 1 → ℂ)) (e : Bool)
    (h : ArchimedeanWeilGroup.Cls a (ArchimedeanWeilGroup.trR {(Sum.inl (e, 0), 0)})) : ArtinGalois.Par.HasRealParameter₂ a {(Sum.inl (e, 0), 0)} := by
  have tr : ∀ x : ArchimedeanLanglandsParameter.W τ, ∀ v, a x v = ArchimedeanWeilGroup.trR {(Sum.inl (e, 0), 0)} x • v := fun x v => by
    rw [end_one, h.2 x]
  refine ⟨Pi.basisFun ℂ (Fin 1), 0, 0, fun _ => e.toNat, ⟨jq, jq_mem_weilGroup τ hτ⟩, jq_val_eq_jv,
    ⟨fun x z i hx => ?_, fun _ _ _ => le_rfl⟩, fun i _ => ?_, ?_⟩
  · rw [tr]
    congr 1
    have hC : ArchimedeanWeilGroup.InC x := by simp [ArchimedeanWeilGroup.InC, hx]
    simp [ArchimedeanWeilGroup.trR, hC, ArchimedeanWeilGroup.trC, AutomorphicRepresentationsGL.restrictRealParameterToComplex, ArchimedeanLanglandsParameter.complexQuasiCharacter]
  · rw [tr]
    have hC : ¬ ArchimedeanWeilGroup.InC jq := by simp [ArchimedeanWeilGroup.InC, jq_val_eq_jv]
    congr 1
    simp [ArchimedeanWeilGroup.trR, hC]
  · cases e <;> simp

theorem isC_trivial_of_class {F : Type} [Field F] {τ : F →+* ℂ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 1 → ℂ))
    (h : ArchimedeanWeilGroup.Cls a (ArchimedeanWeilGroup.trC {((0 : ℤ), (0 : ℂ))})) : ArtinGalois.Par.HasComplexParameter₂ a {((0 : ℤ), (0 : ℂ))} := by
  refine ⟨Pi.basisFun ℂ (Fin 1), 0, 0, ⟨fun x z i hx => ?_, fun _ _ _ => le_rfl⟩, by simp⟩
  rw [end_one, h.2 x]
  congr 1
  simp [ArchimedeanWeilGroup.trC, ArchimedeanLanglandsParameter.complexQuasiCharacter]

end ArtinGaloisProofs.ClassFieldTheoryCharacters
