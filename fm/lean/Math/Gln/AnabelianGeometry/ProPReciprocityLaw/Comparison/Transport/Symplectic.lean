import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open Matrix Family

variable {g : ℕ} {Q Q' : Type} [CommRing Q] [CommRing Q'] {c J : Matrix (Fin (g + g)) (Fin (g + g)) Q}

structure IsHamiltonian (c : Matrix (Fin (g + g)) (Fin (g + g)) Q) : Prop where
  upper : ∀ k j : Fin g, c (k.castAdd g) (j.natAdd g) = c (j.castAdd g) (k.natAdd g)
  lower : ∀ k j : Fin g, c (k.natAdd g) (j.castAdd g) = c (j.natAdd g) (k.castAdd g)
  diag : ∀ k j : Fin g, c (k.natAdd g) (j.natAdd g) = -c (j.castAdd g) (k.castAdd g)

theorem riemannForm_mul_castAdd (k : Fin g) (j : Fin (g + g)) :
    (riemannForm Q g * J) (k.castAdd g) j = J (k.natAdd g) j := by
  simp [mul_apply, Fin.sum_univ_add, riemannForm, one_apply, -Fin.natAdd_eq_addNat]

theorem riemannForm_mul_natAdd (k : Fin g) (j : Fin (g + g)) :
    (riemannForm Q g * J) (k.natAdd g) j = -J (k.castAdd g) j := by
  simp [mul_apply, Fin.sum_univ_add, riemannForm, one_apply, -Fin.natAdd_eq_addNat]

theorem riemannForm_mul_self : riemannForm Q g * riemannForm Q g = -1 := by
  ext i j
  conv_lhs => rw [← Matrix.mul_one (_ * _), Matrix.mul_assoc]
  induction i using Fin.addCases <;> simp only [riemannForm_mul_castAdd, riemannForm_mul_natAdd] <;> rfl

theorem transpose_riemannForm : (riemannForm Q g)ᵀ = -riemannForm Q g := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [riemannForm, one_apply, eq_comm, -Fin.natAdd_eq_addNat]

theorem intCast_riemannForm (i j : Fin (g + g)) : (riemannForm ℤ g i j : Q) = riemannForm Q g i j := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [riemannForm, one_apply, -Fin.natAdd_eq_addNat]

theorem map_riemannForm (φ : Q →+* Q') : (riemannForm Q g).map φ = riemannForm Q' g := by
  ext i j
  rw [map_apply, ← intCast_riemannForm, map_intCast, intCast_riemannForm]

theorem exists_inverse (hJ : Jᵀ * riemannForm Q g * J = riemannForm Q g) (S : Subring Q)
    (hS : ∀ i j, J i j ∈ S) :
    ∃ K : Matrix (Fin (g + g)) (Fin (g + g)) Q, K * J = 1 ∧ ∀ i j, K i j ∈ S := by
  have hE : riemannForm Q g ∈ S.matrix := fun i j => intCast_riemannForm (Q := Q) i j ▸ intCast_mem S _
  have hT : Jᵀ ∈ S.matrix := fun i j => hS j i
  refine ⟨-riemannForm Q g * (Jᵀ * riemannForm Q g), ?_, mul_mem (neg_mem hE) (mul_mem hT hE)⟩
  rw [Matrix.mul_assoc, hJ, Matrix.neg_mul, riemannForm_mul_self, neg_neg]

variable [Algebra ℚ Q] (δ : Derivation ℚ Q Q)

theorem map_derivation_mul (A B : Matrix (Fin (g + g)) (Fin (g + g)) Q) :
    (A * B).map δ = A * B.map δ + A.map δ * B := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, mul_comm]

theorem isHamiltonian_of_symplectic (hJ : Jᵀ * riemannForm Q g * J = riemannForm Q g)
    (hc : J.map δ = c * J) : IsHamiltonian c := by
  obtain ⟨K, hK, -⟩ := exists_inverse hJ ⊤ fun _ _ => trivial
  have hu : IsUnit J := .of_mul_eq_one_right _ hK
  have hE : (riemannForm Q g).map δ = 0 := by
    ext i j
    rw [map_apply, ← intCast_riemannForm, δ.map_intCast, Matrix.zero_apply]
  have hd := congrArg (·.map δ) hJ
  simp only [map_derivation_mul, transpose_map, hc, hE, transpose_mul] at hd
  have hs : riemannForm Q g * c = (riemannForm Q g * c)ᵀ := by
    refine ((isUnit_transpose J).2 hu).mul_left_cancel (hu.mul_right_cancel ?_)
    rw [← sub_eq_zero, ← hd, transpose_mul, transpose_riemannForm]
    noncomm_ring
  have e (i j) : (riemannForm Q g * c) i j = (riemannForm Q g * c) j i := congrFun₂ hs i j
  refine ⟨fun k j => ?_, fun k j => ?_, fun k j => ?_⟩
  · simpa only [riemannForm_mul_natAdd, neg_inj] using e (k.natAdd g) (j.natAdd g)
  · simpa only [riemannForm_mul_castAdd] using e (k.castAdd g) (j.castAdd g)
  · simpa only [riemannForm_mul_castAdd, riemannForm_mul_natAdd] using e (k.castAdd g) (j.natAdd g)

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
