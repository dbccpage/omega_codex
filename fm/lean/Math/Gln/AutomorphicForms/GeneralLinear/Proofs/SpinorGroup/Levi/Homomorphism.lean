import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Levi.RaisingMatrices

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

abbrev gh (h : Matrix (Fin n) (Fin n) R) : Fin n → SpinorMatrix R n := fun i => lc (fM R) (h i)
abbrev MM (h : Matrix (Fin n) (Fin n) R) : SpinorMatrix R n := cliffordProductRowMatrix (gh h)

theorem gh_anti (hr : Rel R n) (h : Matrix (Fin n) (Fin n) R) :
    ∀ i j, gh h i * gh h j + gh h j * gh h i = 0 ∧ gh h i * gh h i = 0 :=
  anti (fM R) (fun i j => hr.ff i j) h

theorem leviMatrix_row_empty (hr : Rel R n) (hw : St_row) (h : Matrix (Fin n) (Fin n) R) :
    MM h (oo n) = Pi.single (oo n) 1 := ((hw R n (gh h)).2 (gh_anti hr h)).1

theorem M_int (hr : Rel R n) (hw : St_row) (h : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    fM R i * MM h = MM h * gh h i := ((hw R n (gh h)).2 (gh_anti hr h)).2.1 i

theorem uniq (hw : St_row) (γ : Fin n → SpinorMatrix R n) {A B : SpinorMatrix R n} (hA : A (oo n) = B (oo n))
    (h1 : ∀ i, fM R i * A = A * γ i) (h2 : ∀ i, fM R i * B = B * γ i) : A = B :=
  (hw R n γ).1 A B hA h1 h2

theorem lc_fM_mul_MM (hr : Rel R n) (hw : St_row) (h : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    lc (fM R) x * MM h = MM h * lc (fM R) (x ᵥ* h) := by
  rw [lc_mul, lc_congr (fun i => M_int hr hw h i), ← mul_lc, lc_vecMul]

theorem mul_row' (h h' : Matrix (Fin n) (Fin n) R) (i : Fin n) : (h * h') i = h i ᵥ* h' := by
  funext k; simp [Matrix.mul_apply, vecMul, dotProduct]

theorem gh_M (hr : Rel R n) (hw : St_row) (h h' : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    gh h i * MM h' = MM h' * gh (h * h') i := by
  show lc (fM R) (h i) * MM h' = MM h' * lc (fM R) ((h * h') i)
  rw [lc_fM_mul_MM hr hw h', mul_row']

theorem M_mul (hr : Rel R n) (hw : St_row) (h h' : Matrix (Fin n) (Fin n) R) :
    MM h * MM h' = MM (h * h') := by
  apply uniq hw (gh (h * h'))
  · rw [mul_row_empty_of_row_eq_single (leviMatrix_row_empty hr hw h), leviMatrix_row_empty hr hw h', leviMatrix_row_empty hr hw (h * h')]
  · intro i
    rw [← mul_assoc, M_int hr hw h i, mul_assoc, gh_M hr hw h h' i, mul_assoc]
  · exact M_int hr hw (h * h')

theorem gh_one (i : Fin n) : gh (1 : Matrix (Fin n) (Fin n) R) i = fM R i := by
  simp [gh, lc, Matrix.one_apply]

theorem M_one (hr : Rel R n) (hw : St_row) : MM (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  apply uniq hw (gh (1 : Matrix (Fin n) (Fin n) R))
  · rw [leviMatrix_row_empty hr hw, one_row]
  · exact M_int hr hw 1
  · intro i; rw [gh_one, mul_one, one_mul]

theorem M_unit (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) : IsUnit (MM (h.val)) :=
  ⟨⟨MM h.val, MM (h⁻¹).val, by rw [M_mul hr hw, ← Units.val_mul, mul_inv_cancel, Units.val_one, M_one hr hw],
    by rw [M_mul hr hw, ← Units.val_mul, inv_mul_cancel, Units.val_one, M_one hr hw]⟩, rfl⟩

theorem leviEmbedding_val₂ (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) : (lv h).val = MM h.val := by
  unfold lv un
  rw [dif_pos (show IsUnit (cliffordProductRowMatrix fun i => lc (fM R) (h.val i)) from M_unit hr hw h)]
  exact IsUnit.unit_spec _

theorem leviEmbedding_one₃ (hr : Rel R n) (hw : St_row) : lv (1 : GL (Fin n) R) = 1 := by
  apply Units.ext; rw [leviEmbedding_val₂ hr hw, Units.val_one, Units.val_one, M_one hr hw]

theorem leviEmbedding_mul₅ (hr : Rel R n) (hw : St_row) (h h' : GL (Fin n) R) : lv (h * h') = lv h * lv h' := by
  apply Units.ext; rw [Units.val_mul, leviEmbedding_val₂ hr hw, leviEmbedding_val₂ hr hw, leviEmbedding_val₂ hr hw, Units.val_mul, M_mul hr hw]

theorem leviEmbedding_inv (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) : (lv h)⁻¹ = lv h⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← leviEmbedding_mul₅ hr hw, mul_inv_cancel, leviEmbedding_one₃ hr hw]

end GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
