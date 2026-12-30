import Gln.Functoriality.Statements.ArchimedeanParameters.CharacterDefs
open NumberField Matrix Complex
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanLanglandsParameter (W)
theorem W_cases {F : Type} [Field F] (τ : F →+* ℂ) (x : W τ) :
    (x.1.val.imJ = 0 ∧ x.1.val.imK = 0) ∨ (x.1.val.re = 0 ∧ x.1.val.imI = 0) := by
  let i : ℍˣ := Units.mk0 ((I : ℂ) : ℍ) (by intro h; simpa using congrArg QuaternionAlgebra.imI h)
  obtain ⟨z, hz⟩ := (x.2.1 i).1 ⟨I, rfl⟩
  have e : x.1.val * ((I : ℂ) : ℍ) = (z : ℍ) * x.1.val := by
    rw [← hz]; simp [i, mul_assoc]
  have e1 := congrArg QuaternionAlgebra.re e
  have e2 := congrArg QuaternionAlgebra.imI e
  have e3 := congrArg QuaternionAlgebra.imJ e
  have e4 := congrArg QuaternionAlgebra.imK e
  simp at e1 e2 e3 e4
  generalize x.1.val.re = a at *; generalize x.1.val.imI = b at *; generalize x.1.val.imJ = c at *; generalize x.1.val.imK = d at *
  by_contra hc
  have h1 : a ^ 2 + b ^ 2 ≠ 0 := fun h => hc (.inr ⟨by nlinarith, by nlinarith⟩)
  have h2 : c ^ 2 + d ^ 2 ≠ 0 := fun h => hc (.inl ⟨by nlinarith, by nlinarith⟩)
  have p : z.im = 1 := mul_left_cancel₀ h1 (by linear_combination -b * e1 * (-1) - a * e2)
  have q : z.im = -1 := mul_left_cancel₀ h2 (by linear_combination d * e3 - c * e4)
  linarith
theorem exists_eq_coeComplex_iff (x : ℍ) : (∃ z : ℂ, x = z) ↔ x.imJ = 0 ∧ x.imK = 0 :=
  ⟨by rintro ⟨z, rfl⟩; simp, fun h => ⟨⟨x.re, x.imI⟩, by ext <;> simp [h.1, h.2]⟩⟩
def quatJ : ℍ := ⟨0, 0, 1, 0⟩
@[simp] theorem quatJ1 : quatJ.re = 0 := rfl
@[simp] theorem quatJ2 : quatJ.imI = 0 := rfl
@[simp] theorem quatJ3 : quatJ.imJ = 1 := rfl
@[simp] theorem quatJ4 : quatJ.imK = 0 := rfl
noncomputable def quatJUnit : ℍˣ := ⟨quatJ, -quatJ, by ext <;> simp, by ext <;> simp⟩
theorem j_mem {F : Type} [Field F] (τ : F →+* ℂ) (h : ComplexEmbedding.IsReal τ) : quatJUnit ∈ W τ := by
  refine ⟨fun y => ?_, ?_⟩
  · show (∃ z : ℂ, y.val = z) ↔ ∃ z : ℂ, quatJ * y.val * (-quatJ) = z
    simp only [exists_eq_coeComplex_iff]
    simp
  · rintro y ⟨a, ha⟩
    have : (τ a).im = 0 := by
      have := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h) a
      exact conj_eq_iff_im.1 this
    ext1
    show y.val * quatJ = quatJ * y.val
    rw [ha]; ext <;> simp [this]
theorem j_not {F : Type} [Field F] (τ : F →+* ℂ) (h : quatJUnit ∈ W τ) : ComplexEmbedding.IsReal τ := by
  refine ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => conj_eq_iff_im.2 ?_)
  by_cases a0 : τ a = 0
  · simp [a0]
  have n0 : ((τ a : ℂ) : ℍ) ≠ 0 := fun e => a0 (Complex.ext (by simpa using congrArg QuaternionAlgebra.re e) (by simpa using congrArg QuaternionAlgebra.imI e))
  have := congrArg (fun u : ℍˣ => u.val.imK) (h.2 (Units.mk0 _ n0) ⟨a, rfl⟩)
  simp [quatJUnit] at this
  linarith
theorem coe_ne {z : ℂ} (h : z ≠ 0) : ((z : ℂ) : ℍ) ≠ 0 := fun e =>
  h (Complex.ext (by simpa using congrArg QuaternionAlgebra.re e) (by simpa using congrArg QuaternionAlgebra.imI e))
def complexUnitToQuat : ℂˣ →* ℍˣ := Units.map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ).toRingHom.toMonoidHom
@[simp] theorem complexUnitToQuat_val (z : ℂˣ) : (complexUnitToQuat z).val = ((z : ℂ) : ℍ) := rfl
theorem inC_iff_exists_eq_coe (x : ℍˣ) : InC x ↔ ∃ z : ℂ, x.val = z := (exists_eq_coeComplex_iff _).symm
theorem inC_complexUnitToQuat (z : ℂˣ) : InC (complexUnitToQuat z) := (inC_iff_exists_eq_coe _).2 ⟨z, rfl⟩
theorem cases {F : Type} [Field F] (τ : F →+* ℂ) (x : W τ) : InC x.1 ∨ InJ x.1 := W_cases τ x
theorem not_both {x : ℍˣ} (h : InC x) (h' : InJ x) : False :=
  x.ne_zero (by ext <;> simp [h.1, h.2, h'.1, h'.2])
theorem exists_eq_complexUnitToQuat_of_inC {x : ℍˣ} (h : InC x) : ∃ z : ℂˣ, x = complexUnitToQuat z ∧ (z : ℂ) = ⟨x.val.re, x.val.imI⟩ := by
  have e : x.val = (((⟨x.val.re, x.val.imI⟩ : ℂ)) : ℍ) := by ext <;> simp [h.1, h.2]
  refine ⟨Units.mk0 ⟨x.val.re, x.val.imI⟩ fun h0 => x.ne_zero (by rw [e, h0]; simp), Units.ext e, rfl⟩
theorem exists_eq_mul_quatJUnit_of_inJ {x : ℍˣ} (h : InJ x) : ∃ z : ℂˣ, x = complexUnitToQuat z * quatJUnit := by
  have e : x.val = (((⟨x.val.imJ, x.val.imK⟩ : ℂ)) : ℍ) * quatJ := by ext <;> simp [h.1, h.2]
  refine ⟨Units.mk0 ⟨x.val.imJ, x.val.imK⟩ fun h0 => x.ne_zero (by rw [e, h0]; simp), Units.ext e⟩
theorem inJ_complexUnitToQuat_mul_quatJUnit (z : ℂˣ) : InJ (complexUnitToQuat z * quatJUnit) := by
  constructor <;> simp [quatJUnit]
theorem complexUnitToQuat_mem_weilGroup {F : Type} [Field F] (τ : F →+* ℂ) (z : ℂˣ) : complexUnitToQuat z ∈ W τ := by
  refine ⟨fun y => ?_, ?_⟩
  · show (∃ w : ℂ, y.val = w) ↔ ∃ w : ℂ, (complexUnitToQuat z * y * (complexUnitToQuat z)⁻¹).val = w
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨z * w * (z⁻¹ : ℂˣ), ?_⟩
      rw [← map_inv, Units.val_mul, Units.val_mul, hw, complexUnitToQuat_val, complexUnitToQuat_val]
      exact ((map_mul Quaternion.ofComplex _ _).trans (congrArg (· * _) (map_mul Quaternion.ofComplex _ _))).symm
    · rintro ⟨w, hw⟩
      refine ⟨(z⁻¹ : ℂˣ) * w * z, ?_⟩
      have : y = complexUnitToQuat z⁻¹ * (complexUnitToQuat z * y * (complexUnitToQuat z)⁻¹) * complexUnitToQuat z := by rw [map_inv]; group
      rw [this, Units.val_mul, Units.val_mul, hw, complexUnitToQuat_val, complexUnitToQuat_val]
      exact ((map_mul Quaternion.ofComplex _ _).trans (congrArg (· * _) (map_mul Quaternion.ofComplex _ _))).symm
  · rintro y ⟨a, ha⟩
    ext1
    rw [Units.val_mul, Units.val_mul, ha, complexUnitToQuat_val]
    ext <;> simp <;> ring
theorem mem_weilGroup_of_inC {F : Type} [Field F] (τ : F →+* ℂ) {x : ℍˣ} (h : InC x) : x ∈ W τ := by
  obtain ⟨z, rfl, -⟩ := exists_eq_complexUnitToQuat_of_inC h
  exact complexUnitToQuat_mem_weilGroup τ z
theorem mem_weilGroup_of_inJ {F : Type} [Field F] (τ : F →+* ℂ) (hτ : IsRealEmbedding τ) {x : ℍˣ} (h : InJ x) : x ∈ W τ := by
  obtain ⟨z, rfl⟩ := exists_eq_mul_quatJUnit_of_inJ h
  exact mul_mem (complexUnitToQuat_mem_weilGroup τ z) (j_mem τ hτ)
theorem inC_of_not_isRealEmbedding {F : Type} [Field F] {τ : F →+* ℂ} (hτ : ¬ IsRealEmbedding τ) (x : W τ) : InC x.1 := by
  refine (cases τ x).resolve_right fun h => hτ (j_not τ ?_)
  obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ h
  have := mul_mem (inv_mem (complexUnitToQuat_mem_weilGroup τ z)) x.2
  rwa [e, inv_mul_cancel_left] at this
theorem mem_iff {F : Type} [Field F] (τ : F →+* ℂ) (x : ℍˣ) : x ∈ W τ ↔ InC x ∨ IsRealEmbedding τ ∧ InJ x :=
  ⟨fun h => (cases τ ⟨x, h⟩).elim .inl fun j => .inr ⟨by_contra fun n => not_both (inC_of_not_isRealEmbedding n ⟨x, h⟩) j, j⟩,
    fun h => h.elim (mem_weilGroup_of_inC τ) fun h => mem_weilGroup_of_inJ τ h.1 h.2⟩
def toW {F : Type} [Field F] (τ : F →+* ℂ) : ℂˣ →* W τ := complexUnitToQuat.codRestrict _ (complexUnitToQuat_mem_weilGroup τ)
@[simp] theorem toWeilGroup_val {F : Type} [Field F] (τ : F →+* ℂ) (z : ℂˣ) : (toW τ z).1 = complexUnitToQuat z := rfl
theorem j_mul (z : ℂˣ) : quatJUnit * complexUnitToQuat z = complexUnitToQuat (star z) * quatJUnit := by
  ext1; ext <;> simp [quatJUnit]
theorem j_sq : quatJUnit * quatJUnit = complexUnitToQuat (-1) := by
  ext1; ext <;> simp [quatJUnit]
theorem norm_complexUnitToQuat (z : ℂˣ) : ‖(complexUnitToQuat z).val‖ = ‖(z : ℂ)‖ := by
  rw [complexUnitToQuat_val, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self, Complex.sq_norm]
  simp [Quaternion.normSq_def', Complex.normSq_apply, sq]
theorem norm_j : ‖quatJUnit.val‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self]
  simp [Quaternion.normSq_def', quatJUnit]
end ArchimedeanWeilGroup.WeilGroupStructure
end
