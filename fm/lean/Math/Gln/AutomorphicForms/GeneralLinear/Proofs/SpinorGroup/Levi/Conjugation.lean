import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Levi.Homomorphism

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem linearCombination_neg_family (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) : lc (fun i => -γ i) x = -lc γ x := by
  simp [lc, smul_neg, Finset.sum_neg_distrib]

theorem lc_fM_mul_lc_eM (hr : Rel R n) (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (y : Fin n → R) :
    lc (fM R) (M i) * lc (eM R) y = (M *ᵥ y) i • (1 : SpinorMatrix R n) - lc (eM R) y * lc (fM R) (M i) := by
  rw [lc_mul, lc_congr (fun j => f_e hr j y), mul_lc]
  simp only [lc, smul_sub, Finset.sum_sub_distrib, smul_smul, mulVec, dotProduct, Finset.sum_smul]

theorem linearCombination_eM_row_empty (hr : Rel R n) (x : Fin n → R) : lc (eM R) x (oo n) = 0 := by
  funext k
  simp [lc, Matrix.sum_apply, hr.vacuumVectorRelations.1]

theorem pM_mul_lc_fM (hr : Rel R n) (y : Fin n → R) : pM R n * lc (fM R) y = -(lc (fM R) y * pM R n) := by
  rw [mul_lc, lc_congr (fun i => (hr.pm.2 i).2), linearCombination_neg_family, lc_mul]

theorem cjA (hr : Rel R n) (hw : St_row) (h : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    MM h * lc (eM R) x = lc (eM R) (h *ᵥ x) * MM h := by
  rw [← sub_eq_zero]
  apply uniq hw (fun i => -gh h i)
  · have e1 : (MM h * lc (eM R) x) (oo n) = 0 := by rw [mul_row_empty_of_row_eq_single (leviMatrix_row_empty hr hw h), linearCombination_eM_row_empty hr]
    have e2 : (lc (eM R) (h *ᵥ x) * MM h) (oo n) = 0 := by rw [row_mul, linearCombination_eM_row_empty hr, zero_vecMul]
    have : (MM h * lc (eM R) x - lc (eM R) (h *ᵥ x) * MM h) (oo n) =
        (MM h * lc (eM R) x) (oo n) - (lc (eM R) (h *ᵥ x) * MM h) (oo n) := rfl
    rw [this, e1, e2, sub_zero]; rfl
  · intro i
    have e1 := M_int hr hw h i
    have e2 : gh h i * lc (eM R) x = (h *ᵥ x) i • (1 : SpinorMatrix R n) - lc (eM R) x * gh h i := lc_fM_mul_lc_eM hr h i x
    have e3 := f_e hr i (h *ᵥ x)
    rw [mul_sub, ← mul_assoc, e1, mul_assoc, e2, ← mul_assoc (fM R i), e3]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_neg, mul_assoc, e1]
    abel
  · intro i; rw [mul_zero, zero_mul]

theorem cjC (hr : Rel R n) (hw : St_row) (h : Matrix (Fin n) (Fin n) R) :
    MM h * pM R n = pM R n * MM h := by
  have hp : pM R n (oo n) = Pi.single (oo n) 1 := hr.vacuumVectorRelations.2.1
  have gp : ∀ i, gh h i * pM R n = -(pM R n * gh h i) := fun i => by rw [pM_mul_lc_fM hr, neg_neg]
  have fp : ∀ i, fM R i * pM R n = -(pM R n * fM R i) := fun i => by rw [(hr.pm.2 i).2, neg_neg]
  apply uniq hw (fun i => -gh h i)
  · rw [mul_row_empty_of_row_eq_single (leviMatrix_row_empty hr hw h), mul_row_empty_of_row_eq_single hp, hp, leviMatrix_row_empty hr hw h]
  · intro i
    rw [← mul_assoc, M_int hr hw h i, mul_assoc, gp, mul_neg, mul_neg, mul_assoc]
  · intro i
    rw [← mul_assoc, fp, neg_mul, mul_assoc, M_int hr hw h i, mul_neg, mul_assoc]

theorem linearCombination_fM_mul_leviEmbedding (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) (x : Fin n → R) :
    lc (fM R) x * (lv h).val = (lv h).val * lc (fM R) (x ᵥ* h.val) := by
  rw [leviEmbedding_val₂ hr hw]; exact lc_fM_mul_MM hr hw h.val x

end GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
