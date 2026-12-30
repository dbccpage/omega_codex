import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.UnramifiedCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TwistedLocalTestFunctions
open ArtinGalois.EllipticWhittakerLocal

section basic
variable {x : LocalCorrespondence.LF} {n : ℕ}

def cm (χ : x.Kˣ →* ℂˣ) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  if h : M.det ≠ 0 then (χ (Units.mk0 M.det h) : ℂ) else 0

def twW (χ : x.Kˣ →* ℂˣ) (W : x.G n → ℂ) (g : x.G n) : ℂ := (χ (Matrix.GeneralLinearGroup.det g) : ℂ) * W g

theorem det_mk (M : Matrix (Fin n) (Fin n) x.K) (h : M.det ≠ 0) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.mkOfDetNeZero M h) = Units.mk0 M.det h :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero])

theorem eval_twistWhittaker (χ : x.Kˣ →* ℂˣ) (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (twW χ W) M = cm χ M * LocalCorrespondence.ev W M := by
  unfold LocalCorrespondence.ev cm twW
  by_cases h : M.det ≠ 0
  · rw [dif_pos h, dif_pos h, dif_pos h, det_mk]
  · rw [dif_neg h, dif_neg h, dif_neg h, zero_mul]

theorem cm_mul (χ : x.Kˣ →* ℂˣ) (A B : Matrix (Fin n) (Fin n) x.K) : cm χ (A * B) = cm χ A * cm χ B := by
  unfold cm
  by_cases hA : A.det ≠ 0
  · by_cases hB : B.det ≠ 0
    · have hAB : (A * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hA hB
      rw [dif_pos hAB, dif_pos hA, dif_pos hB, ← Units.val_mul, ← map_mul]
      congr 3; ext; simp [det_mul]
    · have hAB : ¬ (A * B).det ≠ 0 := by rw [det_mul]; push_neg at hB ⊢; simp [hB]
      rw [dif_neg hAB, dif_neg hB, mul_zero]
  · have hAB : ¬ (A * B).det ≠ 0 := by rw [det_mul]; push_neg at hA ⊢; simp [hA]
    rw [dif_neg hAB, dif_neg hA, zero_mul]

theorem cm_inv_mul (χ : x.Kˣ →* ℂˣ) (A : Matrix (Fin n) (Fin n) x.K) (h : A.det ≠ 0) :
    cm χ A * cm χ⁻¹ A = 1 := by
  unfold cm; rw [dif_pos h, dif_pos h, MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem cm_val (χ : x.Kˣ →* ℂˣ) (g : x.G n) : cm χ g.val = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) := by
  have h : (g.val).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _
  unfold cm; rw [dif_pos h]; congr 2; ext; simp [Matrix.GeneralLinearGroup.val_det_apply]

theorem cm_det_one (χ : x.Kˣ →* ℂˣ) (A : Matrix (Fin n) (Fin n) x.K) (h : A.det = 1) : cm χ A = 1 := by
  have h' : A.det ≠ 0 := by rw [h]; exact one_ne_zero
  unfold cm; rw [dif_pos h']
  have : Units.mk0 A.det h' = 1 := Units.ext (by simp [h])
  rw [this, map_one, Units.val_one]

theorem ev_mul (f : x.G n → ℂ) (s M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun a : x.G n => LocalCorrespondence.ev f (a.val * s)) M = LocalCorrespondence.ev f (M * s) := by
  unfold LocalCorrespondence.ev
  by_cases h : M.det ≠ 0
  · rw [dif_pos h]; rfl
  · have h2 : ¬ (M * s).det ≠ 0 := by rw [det_mul]; push_neg at h ⊢; simp [h]
    rw [dif_neg h, dif_neg h2]

theorem pt (χ : x.Kˣ →* ℂˣ) (W₁ W₂ : x.G n → ℂ) (s M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (twW χ W₁) M * LocalCorrespondence.ev (fun a : x.G n => LocalCorrespondence.ev (twW χ⁻¹ W₂) (a.val * s)) M =
      cm χ⁻¹ s * (LocalCorrespondence.ev W₁ M * LocalCorrespondence.ev (fun a : x.G n => LocalCorrespondence.ev W₂ (a.val * s)) M) := by
  rw [ev_mul, ev_mul, eval_twistWhittaker, eval_twistWhittaker, cm_mul]
  by_cases h : M.det ≠ 0
  · have := cm_inv_mul χ M h
    linear_combination (cm χ⁻¹ s * LocalCorrespondence.ev W₁ M * LocalCorrespondence.ev W₂ (M * s)) * this
  · have : LocalCorrespondence.ev W₁ M = 0 := by unfold LocalCorrespondence.ev; rw [dif_neg h]
    rw [this]; ring

theorem twist_mem_whittakerModel {σ τ : LocalCorrespondence.Irr x n} {χ : x.Kˣ →* ℂˣ} (hT : σ.IsDetCharacterTwist χ τ) {ψ : AddChar x.K Circle}
    {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) : twW χ W ∈ τ.Wh ψ := by
  obtain ⟨e, he⟩ := hT
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, e a, ?_, ?_⟩
  · intro u hu h1 b
    have hdet : Matrix.GeneralLinearGroup.det u = 1 := Units.ext (by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_of_upperTriangular hu]; simp [h1])
    have := he u (e.symm b)
    rw [LinearEquiv.apply_symm_apply, hdet, map_one, Units.val_one, one_smul] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, LinearEquiv.symm_apply_apply]
    exact hΛ u hu h1 (e.symm b)
  · funext g
    simp only [twW, LinearMap.comp_apply, LinearEquiv.coe_coe, he g a, map_smul, LinearEquiv.symm_apply_apply,
      smul_eq_mul]

theorem unipotentQuotientIntegral_const_mul₂ {y : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms y) {m : ℕ} (c : ℂ) (f : y.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun h => c * f h) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [← tsum_mul_left]
  congr 1; funext a
  have : ∀ M, LocalCorrespondence.ev (fun h => c * f h) M = c * LocalCorrespondence.ev f M := by
    intro M; unfold LocalCorrespondence.ev; split_ifs <;> simp
  simp only [this]
  rw [MeasureTheory.integral_const_mul]; ring
end basic

section split
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem whittakerPairFunction_twist (Q : QS G) {m : ℕ} (χ : Q.x.Kˣ →* ℂˣ) (W₁ W₂ : Q.x.G (m + 1) → ℂ)
    (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) :
    Q.SplitTestFunctionOfWhittaker (twW χ W₁) (twW χ⁻¹ W₂) s = cm χ⁻¹ s * Q.SplitTestFunctionOfWhittaker W₁ W₂ s := by
  unfold QS.SplitTestFunctionOfWhittaker QS.per
  rw [← unipotentQuotientIntegral_const_mul₂]
  congr 1; funext h
  exact pt χ W₁ W₂ s _

theorem det_unitriangular_splitPlace (Q : QS G) {n : ℕ} (b : QL.Tri n → Q.x.K) : (Q.uT b).det = 1 := by
  have hb : (Q.uT b).BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    simp only [QS.uT, of_apply]
    rw [if_neg (ne_of_lt hij).symm, dif_neg (not_lt.mpr (le_of_lt hij))]
  rw [Matrix.det_of_upperTriangular hb]
  simp [QS.uT]

theorem whittakerTransform_twist (Q : QS G) {n : ℕ} (χ : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g₁ g₂ : Q.x.G n) :
    Q.SplitWhittakerOfTestFunction (fun s => cm χ⁻¹ s * Φ s) g₁ g₂ =
      (χ (Matrix.GeneralLinearGroup.det g₁) : ℂ) * (χ⁻¹ (Matrix.GeneralLinearGroup.det g₂) : ℂ) * Q.SplitWhittakerOfTestFunction Φ g₁ g₂ := by
  unfold QS.SplitWhittakerOfTestFunction
  rw [← MeasureTheory.integral_const_mul]
  congr 1; funext b
  have h1 : cm χ⁻¹ ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) =
      (χ (Matrix.GeneralLinearGroup.det g₁) : ℂ) * (χ⁻¹ (Matrix.GeneralLinearGroup.det g₂) : ℂ) := by
    rw [cm_mul, cm_mul, cm_val, ← Matrix.coe_units_inv, cm_val, cm_det_one]
    · rw [map_inv, MonoidHom.inv_apply, map_inv, inv_inv]; ring
    · rw [Matrix.det_nonsing_inv, det_unitriangular_splitPlace]; simp
  beta_reduce
  rw [h1]; ring
end split
end ArtinGaloisProofs.TwistedLocalTestFunctions
