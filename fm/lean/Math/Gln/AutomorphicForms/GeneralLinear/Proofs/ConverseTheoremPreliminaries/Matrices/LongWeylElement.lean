import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open Matrix

namespace GeneralLinearForms.Proofs₂.LongWeylElement
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

variable {R : Type} [CommRing R] {n : ℕ}

theorem longElement_mul_apply (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (((wl n : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * A) a b = A (Fin.rev a) b := by
  rw [mul_apply, Finset.sum_eq_single (Fin.rev a)]
  · simp [wl, Fin.revPerm_apply, one_apply]
  · intro c _ hc
    simp [wl, one_apply, Ne.symm hc]
  · intro h; simp at h

theorem mul_longElement_apply (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (A * ((wl n : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) a b = A a (Fin.rev b) := by
  rw [mul_apply, Finset.sum_eq_single (Fin.rev b)]
  · simp [wl, Fin.revPerm_apply, one_apply]
  · intro c _ hc
    have : Fin.rev c ≠ b := fun e => hc (by rw [← e, Fin.rev_rev])
    simp [wl, one_apply, this]
  · intro h; simp at h

theorem conj_apply (X : GL (Fin n) R) (a b : Fin n) :
    ((wl n * X * wl n : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = (X : Matrix (Fin n) (Fin n) R) (Fin.rev a) (Fin.rev b) := by
  rw [Units.val_mul, mul_longElement_apply, Units.val_mul, longElement_mul_apply]

theorem tinv_apply_eq_inv_transpose (g : GL (Fin n) R) (a b : Fin n) :
    ((transposeInverse₃ g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) b a := rfl

theorem uni_inv (hm : GeneralLinearForms.ReductionTheory.MatApi R n) (y : GL (Fin n) R) (hy : GeneralLinearForms.SymmetricFunctions.Uni y) : GeneralLinearForms.SymmetricFunctions.Uni y⁻¹ :=
  ((hm.z0 y⁻¹).1).2 ((hm.qs 0).2.2 y (((hm.z0 y).1).1 hy))

theorem uni_one : GeneralLinearForms.SymmetricFunctions.Uni (1 : GL (Fin n) R) := by
  intro a b _; simp [one_apply]

theorem sup_inv (hm : GeneralLinearForms.ReductionTheory.MatApi R n) (y : GL (Fin n) R) (hy : GeneralLinearForms.SymmetricFunctions.Uni y) :
    GeneralLinearForms.SymmetricFunctions.sup 0 y⁻¹ = -GeneralLinearForms.SymmetricFunctions.sup 0 y := by
  have h1 := hm.sup 0 y y⁻¹ hy (uni_inv hm y hy)
  have h0 := hm.sup 0 1 1 uni_one uni_one
  rw [mul_inv_cancel] at h1
  rw [one_mul] at h0
  have : GeneralLinearForms.SymmetricFunctions.sup 0 (1 : GL (Fin n) R) = 0 := by linear_combination -h0
  rw [this] at h1
  linear_combination -h1

theorem uni_conj (hm : GeneralLinearForms.ReductionTheory.MatApi R n) (y : GL (Fin n) R) (hy : GeneralLinearForms.SymmetricFunctions.Uni y) :
    GeneralLinearForms.SymmetricFunctions.Uni (wl n * transposeInverse₃ y * wl n) := by
  intro a b hba
  rw [conj_apply, tinv_apply_eq_inv_transpose, uni_inv hm y hy (Fin.rev b) (Fin.rev a) (Fin.rev_le_rev.mpr hba)]
  by_cases h : a = b
  · subst h; simp
  · have h' : Fin.rev b ≠ Fin.rev a := fun e => h (Fin.rev_injective e).symm
    simp [h, h']

theorem sup_conj (y : GL (Fin n) R) :
    GeneralLinearForms.SymmetricFunctions.sup 0 (wl n * transposeInverse₃ y * wl n) = GeneralLinearForms.SymmetricFunctions.sup 0 y⁻¹ := by
  unfold GeneralLinearForms.SymmetricFunctions.sup
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun a => Fintype.sum_equiv Fin.revPerm _ _ fun b => ?_
  simp only [Fin.revPerm_apply, conj_apply, tinv_apply_eq_inv_transpose, Fin.val_rev, zero_le, true_and]
  have := a.isLt; have := b.isLt
  split_ifs <;> first | rfl | (exfalso; omega)

theorem invTranspose_mul₁₁ (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := by
  ext a b
  simp [transposeInverse₃, _root_.mul_inv_rev, transpose_mul]

theorem invTranspose_invTranspose₉ (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := by
  ext a b; rfl

theorem det_invTranspose (g : GL (Fin n) R) :
    GeneralLinearGroup.det (transposeInverse₃ g) = (GeneralLinearGroup.det g)⁻¹ := by
  have : GeneralLinearGroup.det (transposeInverse₃ g) = GeneralLinearGroup.det g⁻¹ := Units.ext (by simp [transposeInverse₃, det_transpose])
  rw [this, map_inv]

theorem tinv_wl_eq_wl : transposeInverse₃ (wl n : GL (Fin n) R) = wl n := by
  ext a b
  by_cases h : Fin.rev a = b
  · subst h; simp [transposeInverse₃, wl]
  · have h' : b ≠ Fin.rev a := fun e => h e.symm
    simp [transposeInverse₃, wl, one_apply, h]

theorem longWeylElement_mul_self : (wl n : GL (Fin n) R) * wl n = 1 := by
  ext a b
  rw [Units.val_mul, longElement_mul_apply]
  simp [wl, one_apply]

theorem invTranspose_blockEmbed {m : ℕ} (h : m ≤ n) (g : GL (Fin m) R) : transposeInverse₃ (up h g) = up h (transposeInverse₃ g) := by
  apply Units.ext
  simp [transposeInverse₃, up, transpose_add, transpose_mul, transpose_sub, Matrix.mul_assoc]

theorem map_longElement {R' : Type} [CommRing R'] (f : R →+* R') :
    GeneralLinearGroup.map f (wl n : GL (Fin n) R) = wl n := by
  ext a b
  simp [wl, one_apply]

theorem map_invTranspose₄ {R' : Type} [CommRing R'] (f : R →+* R') (g : GL (Fin n) R) :
    GeneralLinearGroup.map f (transposeInverse₃ g) = transposeInverse₃ (GeneralLinearGroup.map f g) := by
  ext a b
  rw [GeneralLinearGroup.map_apply, tinv_apply_eq_inv_transpose, tinv_apply_eq_inv_transpose, ← GeneralLinearGroup.map_inv, GeneralLinearGroup.map_apply]

theorem main : GeneralLinearForms.ReductionTheory.St_mat → InverseTransposeLongWeylRules := by
  intro hmat R _ n
  have hm := hmat R n
  refine ⟨fun g h => ⟨invTranspose_mul₁₁ g h, invTranspose_invTranspose₉ g, det_invTranspose g⟩, tinv_wl_eq_wl, longWeylElement_mul_self,
    fun y hy => ⟨uni_conj hm y hy, by rw [sup_conj, sup_inv hm y hy]⟩,
    fun m h g => invTranspose_blockEmbed h g, fun R' _ f => ⟨map_longElement f, fun g => map_invTranspose₄ f g⟩⟩

end GeneralLinearForms.Proofs₂.LongWeylElement
