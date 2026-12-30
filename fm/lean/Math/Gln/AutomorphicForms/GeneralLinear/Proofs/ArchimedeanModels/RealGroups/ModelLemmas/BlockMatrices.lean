import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BlockMatrices

open Complex Matrix RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.ModelBlockMatrices
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem c4 (T : GL (Fin 1) 𝕜) (h : GL (Fin l) 𝕜) : bl 1 h * bl T 1 = bl T 1 * bl 1 h := by
  apply Units.ext
  simp [bl, fromBlocks_multiply]

theorem c7 (T : GL (Fin 1) 𝕜) (h : GL (Fin l) 𝕜) : (bl T h).val.det = T.val.det * h.val.det := by
  simp [bl, Matrix.det_fromBlocks_zero₂₁]

theorem c6 (t₀ : 𝕜ˣ) : (dg fun _ : Fin 1 => t₀).val.det = t₀.val ∧ dt (dg fun _ : Fin 1 => t₀) = t₀ := by
  have h : (dg fun _ : Fin 1 => t₀).val.det = t₀.val := by simp [dg]
  exact ⟨h, Units.ext h⟩

theorem c5 (n : ℕ) (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (hy : Uni y) : (y * dg t).val.det = ∏ i, (t i).val := by
  have h1 : y.val.det = 1 := by
    rw [Matrix.det_of_upperTriangular (M := y.val) (fun i j hij => by
      have := hy i j (le_of_lt hij)
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      rw [this, if_neg hne])]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hy i i le_rfl, if_pos rfl]
  rw [Units.val_mul, Matrix.det_mul, h1, one_mul]
  simp [dg]

theorem c3 (h : GL (Fin l) 𝕜) (u : Fin 1 → Fin l → 𝕜) : ∃ u' : Fin 1 → Fin l → 𝕜, bl (1 : GL (Fin 1) 𝕜) h * hi u = hi u' * bl 1 h := by
  refine ⟨fun a b => (of u * h.inv) a b, ?_⟩
  apply Units.ext
  have e : (of fun a b => (of u * h.inv) a b) = of u * h.inv := rfl
  simp only [bl, hi, Units.val_mul, Units.val_one]
  rw [e]
  simp [fromBlocks_multiply, Matrix.mul_assoc]

theorem c2 (t : Fin (1 + l) → 𝕜ˣ) : dg t = bl (dg fun _ : Fin 1 => t i0) 1 * bl 1 (dg fun j => t (lw j)) := by
  apply Units.ext
  simp only [bl, dg, Units.val_mul, Units.val_one]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_one]
  simp only [Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv, fromBlocks_multiply, Matrix.fromBlocks_diagonal, Matrix.diagonal_mul_diagonal, Matrix.submatrix_diagonal_equiv,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have : a = 0 := Subsingleton.elim _ _
    subst this
    simp [i0]
  · simp [lw]

theorem c1 (y : GL (Fin (1 + l)) 𝕜) (hy : Uni y) : ∃ (u : Fin 1 → Fin l → 𝕜) (y' : GL (Fin l) 𝕜), Uni y' ∧ y = hi u * bl 1 y' := by
  let D : Matrix (Fin l) (Fin l) 𝕜 := of fun a b => y.val (lw a) (lw b)
  let B : Matrix (Fin 1) (Fin l) 𝕜 := of fun _ b => y.val i0 (lw b)
  have hlw : ∀ a b : Fin l, b ≤ a → (lw b : Fin (1 + l)) ≤ lw a := fun a b h => by
    simp only [lw, Fin.le_def, Fin.val_natAdd] at *; omega
  have hinj : ∀ a b : Fin l, (lw a : Fin (1 + l)) = lw b ↔ a = b := fun a b => by
    simp only [lw, Fin.ext_iff, Fin.val_natAdd]; omega
  have hDu : ∀ a b : Fin l, b ≤ a → D a b = if a = b then 1 else 0 := by
    intro a b h
    show y.val (lw a) (lw b) = _
    rw [hy _ _ (hlw a b h)]
    simp only [hinj]
  have hDd : D.det = 1 := by
    rw [Matrix.det_of_upperTriangular (M := D) (fun i j hij => by
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      rw [hDu i j (le_of_lt hij), if_neg hne])]
    exact Finset.prod_eq_one fun i _ => by rw [hDu i i le_rfl, if_pos rfl]
  have hDun : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).2 (by rw [hDd]; exact isUnit_one)
  refine ⟨fun a b => (B * hDun.unit.inv) a b, hDun.unit, hDu, ?_⟩
  apply Units.ext
  have e : (of fun a b => (B * hDun.unit.inv) a b) = B * hDun.unit.inv := rfl
  simp only [bl, hi, Units.val_mul, Units.val_one]
  rw [e]
  have hinv : hDun.unit.inv * D = 1 := hDun.unit.inv_val
  have hval : hDun.unit.val = D := rfl
  rw [hval]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_assoc, hinv]
  refine Matrix.ext fun i j => ?_
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb
    simp [hy _ _ le_rfl]
  · have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp [B, i0, lw]
  · have hb : b = 0 := Subsingleton.elim _ _
    subst hb
    have h1 : (Fin.castAdd l (0 : Fin 1) : Fin (1 + l)) ≤ Fin.natAdd 1 a := by simp [Fin.le_def]
    have h2 : (Fin.natAdd 1 a : Fin (1 + l)) ≠ Fin.castAdd l (0 : Fin 1) := by simp [Fin.ext_iff]
    simp [hy _ _ h1, h2]
  · simp [D, lw]

theorem main : St_blk := fun 𝕜 _ l => ⟨c1, c2, c3, c4, c5, c6, c7⟩

end GeneralLinearForms.Proofs₂.ModelBlockMatrices
