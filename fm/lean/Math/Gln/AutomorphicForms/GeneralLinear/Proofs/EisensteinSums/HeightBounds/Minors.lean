import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.BigCellSection

open Complex Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinHeightMinors
open GeneralLinearForms.EisensteinSums GeneralLinearForms.SatakeSystemBackground

theorem main : St_min := by
  intro R _ i l d ξ B h
  have sub : ∀ e : Fin l → Fin l ⊕ Fin i, (fromCols 1 ξ).submatrix id e = d * B.submatrix id e := fun e => by
    rw [h]; ext a b; simp [Matrix.mul_apply]
  constructor
  · rw [← Matrix.det_mul, ← sub]
    have : (fromCols (1 : Matrix (Fin l) (Fin l) R) ξ).submatrix id Sum.inl = 1 := by ext a b; simp
    rw [this, Matrix.det_one]
  · intro a b
    rw [← Matrix.det_mul, ← sub]
    have : (fromCols (1 : Matrix (Fin l) (Fin l) R) ξ).submatrix id (fun j => if j = a then Sum.inr b else Sum.inl j) = (1 : Matrix (Fin l) (Fin l) R).updateCol a fun r => ξ r b := by
      ext r c
      by_cases hc : c = a
      · subst hc; simp
      · simp [hc, Matrix.updateCol_apply]
    rw [this, ← Matrix.cramer_apply, Matrix.cramer_one]
    rfl

end GeneralLinearForms.Proofs₂.EisensteinHeightMinors
