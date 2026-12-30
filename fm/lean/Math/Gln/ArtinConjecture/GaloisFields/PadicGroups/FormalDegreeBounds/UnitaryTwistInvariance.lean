import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.DualUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.UnramifiedCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open ArtinGalois.EllipticWhittakerLocal

section tw
variable {x : LocalCorrespondence.LF} {n : ℕ}

def twF (χ : x.Kˣ →* ℂˣ) (W : x.G n → ℂ) : x.G n → ℂ := fun g => (χ (GeneralLinearGroup.det g) : ℂ) * W g

theorem det_uni (u : x.G n) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) :
    GeneralLinearGroup.det u = 1 := by
  ext
  simp only [GeneralLinearGroup.val_det_apply, Units.val_one]
  rw [Matrix.det_of_upperTriangular h1]
  simp [h2]

theorem twist_mem_whittaker {σ σ' : LocalCorrespondence.Irr x n} {χ : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ σ') {ψ : AddChar x.K Circle} {W : x.G n → ℂ}
    (hW : W ∈ σ.Wh ψ) : twF χ W ∈ σ'.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  obtain ⟨e, he⟩ := h
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, e a, fun u hu1 hu2 b => ?_, ?_⟩
  · have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
    rw [hb, he u (e.symm b), det_uni u hu1 hu2, map_one, Units.val_one, one_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hΛ u hu1 hu2 (e.symm b)
  · funext g
    simp only [twF, LinearMap.comp_apply, LinearEquiv.coe_coe, he g a, map_smul, LinearEquiv.symm_apply_apply,
      smul_eq_mul]

theorem twist_twist_inv (χ : x.Kˣ →* ℂˣ) (W : x.G n → ℂ) : twF χ (twF χ⁻¹ W) = W := by
  funext g
  simp only [twF, MonoidHom.inv_apply, ← mul_assoc, Units.val_inv_eq_inv_val]
  rw [mul_inv_cancel₀ (Units.ne_zero _), one_mul]

theorem twist_apply_one (χ : x.Kˣ →* ℂˣ) (W : x.G n → ℂ) : twF χ W 1 = W 1 := by
  simp [twF]

theorem unit_mul_conj {c : ℂ} (h : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem kirD_twF_twF_of_unitary (D : LocalCorrespondence.Ms x) {m : ℕ} {χ : x.Kˣ →* ℂˣ} (hu : ∀ z, ‖(χ z : ℂ)‖ = 1) (W W₁ : x.G (m + 1) → ℂ) :
    kirD D (twF χ W) (twF χ W₁) = kirD D W W₁ := by
  unfold kirD
  congr 1
  funext h
  unfold LocalCorrespondence.ev
  split_ifs with hd
  · simp only [twF, map_mul]
    have := unit_mul_conj (hu (GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero _ hd)))
    calc _ = ((χ (GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero _ hd)) : ℂ) *
          conj (χ (GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero _ hd)) : ℂ)) *
          (W (GeneralLinearGroup.mkOfDetNeZero _ hd) * conj (W₁ (GeneralLinearGroup.mkOfDetNeZero _ hd))) := by ring
      _ = _ := by rw [this, one_mul]
  · simp

theorem intN_const_mul (D : LocalCorrespondence.Ms x) {m : ℕ} (c : ℂ) (f : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun h => c * f h) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [← tsum_mul_left]
  congr 1
  funext a
  have e : ∀ M, LocalCorrespondence.ev (fun h => c * f h) M = c * LocalCorrespondence.ev f M := by
    intro M; unfold LocalCorrespondence.ev; split_ifs <;> simp
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul]
  ring

def cs (χ : x.Kˣ →* ℂˣ) {N : ℕ} (s : Matrix (Fin N) (Fin N) x.K) : ℂ :=
  if h : s.det ≠ 0 then ((χ (Units.mk0 s.det h))⁻¹ : ℂˣ) else 1

theorem cs_norm {χ : x.Kˣ →* ℂˣ} (hu : ∀ z, ‖(χ z : ℂ)‖ = 1) {N : ℕ} (s : Matrix (Fin N) (Fin N) x.K) :
    ‖cs χ s‖ = 1 := by
  unfold cs
  split_ifs
  · rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  · simp

end tw

section qs
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem phiW_twist {m : ℕ} (χ : Q.x.Kˣ →* ℂˣ) (W₁ W₂ : Q.x.G (m + 1) → ℂ) (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) :
    Q.SplitTestFunctionOfWhittaker (twF χ W₁) (twF χ⁻¹ W₂) s = cs χ s * Q.SplitTestFunctionOfWhittaker W₁ W₂ s := by
  unfold QS.SplitTestFunctionOfWhittaker QS.per
  rw [← intN_const_mul]
  congr 1
  funext h
  set M := QL.d1 (Q.up h).val
  unfold LocalCorrespondence.ev
  by_cases hM : M.det ≠ 0
  · simp only [dif_pos hM]
    by_cases hs : s.det ≠ 0
    · have hMs : ((GeneralLinearGroup.mkOfDetNeZero M hM).val * s).det ≠ 0 := by
        rw [Matrix.det_mul]; exact mul_ne_zero hM hs
      simp only [dif_pos hMs]
      have hdet : GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero _ hMs) =
          GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero M hM) * Units.mk0 s.det hs := by
        ext; simp [Matrix.det_mul]
      simp only [twF, hdet, map_mul, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, cs, dif_pos hs]
      field_simp
    · have hMs : ¬ ((GeneralLinearGroup.mkOfDetNeZero M hM).val * s).det ≠ 0 := by
        rw [Matrix.det_mul]; push_neg at hs ⊢; rw [hs, mul_zero]
      simp only [dif_neg hMs]
      simp
  · simp only [dif_neg hM]
    simp

theorem inverseFormalDegree_unitaryTwist {m : ℕ} {σ₁ σ₂ σ₁' σ₂' : LocalCorrespondence.Irr Q.x (m + 1)} {χ : Q.x.Kˣ →* ℂˣ} (hu : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (h1 : σ₁.IsDetCharacterTwist χ σ₁') (h2 : σ₂.IsDetCharacterTwist χ⁻¹ σ₂') (W₁ W₂ : Q.x.G (m + 1) → ℂ) (b : ℂ)
    (hb : Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b) : Q.Bv (Q.SplitTestFunctionOfWhittaker (twF χ W₁) (twF χ⁻¹ W₂)) σ₁' σ₂' b := by
  have hu' : ∀ z, ‖((χ⁻¹) z : ℂ)‖ = 1 := fun z => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  obtain ⟨Wb₁, hWb₁, Wb₂, hWb₂, hid, hb1⟩ := hb
  have h1s : σ₁'.IsDetCharacterTwist χ⁻¹ σ₁ := ArtinGaloisProofs.FamilyCount.isTw_symm h1
  have h2s : σ₂'.IsDetCharacterTwist χ⁻¹⁻¹ σ₂ := ArtinGaloisProofs.FamilyCount.isTw_symm h2
  refine ⟨twF χ Wb₁, twist_mem_whittaker h1 hWb₁, twF χ⁻¹ Wb₂, twist_mem_whittaker h2 hWb₂, fun V₁ hV₁ V₂ hV₂ => ?_, ?_⟩
  · have e1 : V₁ = twF χ (twF χ⁻¹ V₁) := (twist_twist_inv χ V₁).symm
    have e2 : V₂ = twF χ⁻¹ (twF χ⁻¹⁻¹ V₂) := (twist_twist_inv χ⁻¹ V₂).symm
    have hV₁' : twF χ⁻¹ V₁ ∈ σ₁.Wh Q.D.ψ := twist_mem_whittaker h1s hV₁
    have hV₂' : twF χ⁻¹⁻¹ V₂ ∈ σ₂.Wh Q.D.ψ⁻¹ := twist_mem_whittaker h2s hV₂
    rw [e1, e2, kirD_twF_twF_of_unitary Q.D hu, kirD_twF_twF_of_unitary Q.D hu', hid _ hV₁' _ hV₂']
    congr 1
    funext s
    rw [phiW_twist Q χ W₁ W₂ s, phiW_twist Q χ (twF χ⁻¹ V₁) (twF χ⁻¹⁻¹ V₂) s, map_mul]
    have := unit_mul_conj (cs_norm hu s)
    calc _ = (cs χ s * conj (cs χ s)) * (Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker (twF χ⁻¹ V₁) (twF χ⁻¹⁻¹ V₂) s)) := by
          rw [this, one_mul]
      _ = _ := by ring
  · rw [twist_apply_one, twist_apply_one]; exact hb1

end qs
end ArtinGaloisProofs.SplitPlacesMass
