import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Levi.Conjugation

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem M_one_entry (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) (i j : Fin n) :
    (lv h).val (ix n {i}) (ix n {j}) = h.val i j := by
  rw [leviEmbedding_val₂ hr hw]
  show cliffordProductRowMatrix (gh h.val) (ix n {i}) (ix n {j}) = _
  rw [row_single]
  exact ((hr.co 0 (h.val i) 0 (lc (fM R) (h.val i)) (by rw [lc_zero, zero_add, zero_smul, add_zero])).2 j).1

theorem M_deg (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) (I J : Finset (Fin n)) (hIJ : I.card ≠ J.card) :
    (lv h).val (ix n I) (ix n J) = 0 := by
  rw [leviEmbedding_val₂ hr hw]
  exact row_deg (gh h.val) (fun i => raise_lc _) I J hIJ

theorem leviMatrix_col_empty (hr : Rel R n) (hw : St_row) (h : Matrix (Fin n) (Fin n) R) (k : Fin (2 ^ n)) :
    MM h k (oo n) = (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k := by
  by_cases hk : k = oo n
  · rw [hk, leviMatrix_row_empty hr hw h]
  · rw [Pi.single_eq_of_ne hk]
    have hc : ((ix n).symm k).card ≠ (∅ : Finset (Fin n)).card := by
      rw [Finset.card_empty]
      intro hc
      apply hk
      rw [← Equiv.apply_symm_apply (ix n) k, Finset.card_eq_zero.mp hc]
    have := row_deg (gh h) (fun i => raise_lc _) ((ix n).symm k) ∅ hc
    rwa [Equiv.apply_symm_apply] at this

theorem lc_transpose_e (y : Fin n → R) : (lc (eM R) y)ᵀ = lc (fM R) y := by
  simp [lc, transpose_sum, eM]

theorem tr_M (hr : Rel R n) (hw : St_row) (g : Matrix (Fin n) (Fin n) R) : MM gᵀ = (MM g)ᵀ := by
  apply uniq hw (gh gᵀ)
  · rw [leviMatrix_row_empty hr hw]
    funext k
    exact (leviMatrix_col_empty hr hw g k).symm
  · exact M_int hr hw gᵀ
  · intro i
    have h1 := cjA hr hw g (Pi.single i 1)
    rw [lc_single, mulVec_single_one] at h1
    have h2 := congrArg transpose h1
    rw [transpose_mul, transpose_mul] at h2
    have et : (eM R i)ᵀ = fM R i := transpose_transpose _
    have lt : (lc (eM R) (g.col i))ᵀ = lc (fM R) (gᵀ i) := by rw [lc_transpose_e]; rfl
    rw [et, lt] at h2
    exact h2

theorem lv_tinv_eq_tinv_lv (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) : lv (GeneralLinearForms.RankinSelbergDefinitions.transposeInverse₃ h) = GeneralLinearForms.RankinSelbergDefinitions.transposeInverse₃ (lv h) := by
  apply Units.ext
  rw [leviEmbedding_val₂ hr hw]
  show MM h.invᵀ = (lv h).invᵀ
  have e : (lv h).inv = MM h.inv := by
    rw [Units.inv_eq_val_inv, leviEmbedding_inv hr hw, leviEmbedding_val₂ hr hw, Units.inv_eq_val_inv]
  rw [e, tr_M hr hw]

end GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
