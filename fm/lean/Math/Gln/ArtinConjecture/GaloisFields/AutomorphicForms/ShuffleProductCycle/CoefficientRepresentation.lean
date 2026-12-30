import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.VertexAction
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

theorem finsum_cond_equiv {M : Type} (e : M ≃ M) (p q : M → Prop) (f f' : M → ℂ) (c : ℂ)
    (hpq : ∀ k, p k ↔ q (e k)) (hf : ∀ k, p k → f k = c * f' (e k)) :
    (∑ᶠ (k) (_ : p k), f k) = c * ∑ᶠ (k) (_ : q k), f' k := by
  calc (∑ᶠ (k) (_ : p k), f k) = ∑ᶠ k, (∑ᶠ (_ : q (e k)), c * f' (e k)) := by
        refine finsum_congr fun k => ?_
        rw [finsum_eq_if, finsum_eq_if]
        by_cases hk : p k
        · rw [if_pos hk, if_pos ((hpq k).1 hk), hf k hk]
        · rw [if_neg hk, if_neg (fun h => hk ((hpq k).2 h))]
    _ = ∑ᶠ k, ∑ᶠ (_ : q k), c * f' k := finsum_comp_equiv e (f := fun k => ∑ᶠ (_ : q k), c * f' k)
    _ = c * ∑ᶠ (k) (_ : q k), f' k := by
        rw [mul_finsum]
        refine finsum_congr fun k => ?_
        rw [finsum_eq_if, finsum_eq_if]
        split_ifs <;> simp

theorem dot_eq1 {δ : Type} [Fintype δ] (c : ℂ) (R Q : Matrix δ δ ℂ) (v' v : δ → ℂ) :
    v' ⬝ᵥ (c • (R * Q)) *ᵥ v = c * ((Rᵀ *ᵥ v') ⬝ᵥ Q *ᵥ v) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, smul_eq_mul]

theorem dot_eq2 {δ : Type} [Fintype δ] (c : ℂ) (R Q : Matrix δ δ ℂ) (v' v : δ → ℂ) :
    v' ⬝ᵥ (c • (Q * R)) *ᵥ v = c * (v' ⬝ᵥ Q *ᵥ (R *ᵥ v)) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, smul_eq_mul]

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def emb (X : Setup K N) (k : Matrix (Fin N) (Fin N) K) : X.ι → ℂ := fun i => i.1.1 (k i.2.1 i.2.2)

theorem T1_emb (X : Setup K N) (g : GL (Fin N) K) (k : Matrix (Fin N) (Fin N) K) :
    T1 X g *ᵥ emb X k = emb X ((g⁻¹).val * k) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [T1_row]
  simp [emb, Matrix.mul_apply, map_sum, map_mul]

theorem T2_emb (X : Setup K N) (g : GL (Fin N) K) (k : Matrix (Fin N) (Fin N) K) :
    T2 X g *ᵥ emb X k = emb X (k * g.val) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [T2_row]
  simp [emb, Matrix.mul_apply, map_sum, map_mul, mul_comm]

theorem generalLinearGroup_map_inv_val₂ (σ : K →+* ℂ) (g : GL (Fin N) K) :
    ((Matrix.GeneralLinearGroup.map σ g)⁻¹).val = (g⁻¹).val.map σ := by
  rw [← map_inv]; rfl

theorem det_map_ne (σ : K →+* ℂ) (g : GL (Fin N) K) : (g.val.map σ).det ≠ 0 :=
  (Matrix.isUnits_det_units (Matrix.GeneralLinearGroup.map σ g)).ne_zero

theorem det_map_inv (σ : K →+* ℂ) (g : GL (Fin N) K) : ((g⁻¹).val.map σ).det = ((g.val.map σ).det)⁻¹ := by
  rw [← generalLinearGroup_map_inv_val₂]
  exact det_inv_gl _

theorem det_T1 (X : Setup K N) (g : GL (Fin N) K) :
    (T1 X g).det = ∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ N := by
  let e : X.ι ≃ Fin N × (X.Φ × Fin N) :=
    ⟨fun i => (i.2.1, (i.1, i.2.2)), fun p => (p.2.1, (p.1, p.2.2)), fun _ => rfl, fun _ => rfl⟩
  have h : (T1 X g).submatrix e.symm e.symm = Matrix.blockDiagonal (fun p : X.Φ × Fin N => (g⁻¹).val.map p.1.1) := by
    ext ⟨f, p⟩ ⟨a, p'⟩
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, T1, Matrix.of_apply]
    by_cases hp : p = p'
    · subst hp; simp [e]
    · rw [if_neg hp, if_neg]
      simp only [e, Equiv.coe_fn_symm_mk]
      exact fun h => hp (Prod.ext h.1 h.2)
  rw [← Matrix.det_submatrix_equiv_self e.symm, h, Matrix.det_blockDiagonal, Fintype.prod_prod_type]
  simp [Finset.prod_const]

theorem det_T2 (X : Setup K N) (g : GL (Fin N) K) :
    (T2 X g).det = ∏ σ : X.Φ, (g.val.map σ.1).det ^ N := by
  let e : X.ι ≃ Fin N × (X.Φ × Fin N) :=
    ⟨fun i => (i.2.2, (i.1, i.2.1)), fun p => (p.2.1, (p.2.2, p.1)), fun _ => rfl, fun _ => rfl⟩
  have h : (T2 X g).submatrix e.symm e.symm = Matrix.blockDiagonal (fun p : X.Φ × Fin N => (g.val.map p.1.1)ᵀ) := by
    ext ⟨f, p⟩ ⟨a, p'⟩
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, T2, Matrix.of_apply]
    by_cases hp : p = p'
    · subst hp; simp [e]
    · rw [if_neg hp, if_neg]
      simp only [e, Equiv.coe_fn_symm_mk]
      exact fun h => hp (Prod.ext h.1 h.2)
  rw [← Matrix.det_submatrix_equiv_self e.symm, h, Matrix.det_blockDiagonal, Fintype.prod_prod_type]
  simp [Finset.prod_const]

theorem T1_unit (X : Setup K N) (g : GL (Fin N) K) : IsUnit (T1 X g).det := by
  rw [det_T1, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro σ _
  rw [det_map_inv]
  exact pow_ne_zero _ (inv_ne_zero (det_map_ne _ g))

theorem T2_unit (X : Setup K N) (g : GL (Fin N) K) : IsUnit (T2 X g).det := by
  rw [det_T2, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro σ _
  exact pow_ne_zero _ (det_map_ne _ g)

theorem mulVec_inj {J : Type} [Fintype J] [DecidableEq J] (S : Matrix J J ℂ) (hS : IsUnit S.det) (l l' : J → ℂ)
    (h : S *ᵥ l = S *ᵥ l') : l = l' := by
  have := congrArg (fun w => S⁻¹ *ᵥ w) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS] using this

theorem rho_false (X : Setup K N) (g : GL (Fin N) K) :
    X.ρ false g = tens (fun σ => X.ξ σ (Matrix.GeneralLinearGroup.map σ g)) := by
  ext s t
  simp only [Setup.ρ, Bool.false_eq_true, if_false, Setup.tensorRepMatrix, tens, Matrix.of_apply]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [dif_pos (det_map_ne σ g)]
  have e : GeneralLinearGroup.mkOfDetNeZero ((g.val).map σ) (det_map_ne σ g) = GeneralLinearGroup.map σ g :=
    Units.ext rfl
  rw [e]

theorem rho_true (X : Setup K N) (g : GL (Fin N) K) :
    (X.ρ true g)ᵀ = tens (fun σ => X.ξ σ (Matrix.GeneralLinearGroup.map σ g)⁻¹) := by
  ext s t
  simp only [Setup.ρ, if_true, Matrix.transpose_transpose, Setup.tensorRepMatrix, tens, Matrix.of_apply]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have hne : ((g⁻¹).val.map σ).det ≠ 0 := by rw [det_map_inv]; exact inv_ne_zero (det_map_ne σ g)
  rw [dif_pos hne]
  have e : GeneralLinearGroup.mkOfDetNeZero ((g⁻¹).val.map σ) hne = (GeneralLinearGroup.map σ g)⁻¹ :=
    Units.ext (by rw [generalLinearGroup_map_inv_val₂]; rfl)
  rw [e]

end ArtinGaloisProofs.z6cyc2
