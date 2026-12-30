import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {F : Type} [Field F] {g : ℕ}

def spw (u v : Fin g ⊕ Fin g → F) : F := (J (Fin g) F *ᵥ u) ⬝ᵥ v

def sps (s : Fin g → Prop) (v : Fin g ⊕ Fin g → F) : Prop := ∀ i, v i ≠ 0 → s (i.elim id id)

theorem J_mulVec_inl (v : Fin g ⊕ Fin g → F) (i : Fin g) : (J (Fin g) F *ᵥ v) (.inl i) = -v (.inr i) := by
  simp [J, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem J_mulVec_inr (v : Fin g ⊕ Fin g → F) (i : Fin g) : (J (Fin g) F *ᵥ v) (.inr i) = v (.inl i) := by
  simp [J, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem J_mulVec_J_mulVec₂ (v : Fin g ⊕ Fin g → F) : J (Fin g) F *ᵥ (J (Fin g) F *ᵥ v) = -v := by
  rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]

theorem sps_J_mulVec {s : Fin g → Prop} {v : Fin g ⊕ Fin g → F} (h : sps s v) : sps s (J (Fin g) F *ᵥ v) := by
  intro i hi
  rcases i with i | i
  · rw [J_mulVec_inl] at hi
    exact h (.inr i) (neg_ne_zero.mp hi)
  · rw [J_mulVec_inr] at hi
    exact h (.inl i) hi

theorem eq_of_forall_dotProduct_eq {a b : Fin g ⊕ Fin g → F} (h : ∀ x, a ⬝ᵥ x = b ⬝ᵥ x) : a = b := by
  funext i
  simpa [dotProduct_single] using h (Pi.single i 1)

theorem matrix_eq_of_forall_mulVec_eq {A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i k
  simpa [mulVec, dotProduct_single] using congrFun (h (Pi.single k 1)) i

theorem transpose_mulVec_dotProduct (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) (y x : Fin g ⊕ Fin g → F) :
    (Mᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (M *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_mulVec]

theorem symplecticForm_self₂ (v : Fin g ⊕ Fin g → F) : spw v v = 0 := by
  rw [spw, dotProduct, Fintype.sum_sum_type]
  simp only [J_mulVec_inl, J_mulVec_inr]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ => by ring

theorem symplecticForm_antisymm (u v : Fin g ⊕ Fin g → F) : spw u v = -spw v u := by
  rw [spw, spw, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [J_mulVec_inl, J_mulVec_inr]
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem w_add_l (u v x : Fin g ⊕ Fin g → F) : spw (u + v) x = spw u x + spw v x := by
  simp [spw, mulVec_add, add_dotProduct]

theorem w_add_r (u v x : Fin g ⊕ Fin g → F) : spw x (u + v) = spw x u + spw x v := by
  simp [spw, dotProduct_add]

theorem w_sub_r (u v x : Fin g ⊕ Fin g → F) : spw x (u - v) = spw x u - spw x v := by
  simp [spw, dotProduct_sub]

theorem w_sub_l (u v x : Fin g ⊕ Fin g → F) : spw (u - v) x = spw u x - spw v x := by
  simp [spw, mulVec_sub, sub_dotProduct]

theorem w_smul_l (c : F) (u x : Fin g ⊕ Fin g → F) : spw (c • u) x = c * spw u x := by
  simp [spw, mulVec_smul, smul_dotProduct]

theorem w_smul_r (c : F) (u x : Fin g ⊕ Fin g → F) : spw x (c • u) = c * spw x u := by
  simp [spw, dotProduct_smul]

theorem w_zero_r (x : Fin g ⊕ Fin g → F) : spw x 0 = 0 := by simp [spw]

theorem w_zero_l (x : Fin g ⊕ Fin g → F) : spw 0 x = 0 := by simp [spw]

theorem infinitesimalTransvection_mulVec (v x : Fin g ⊕ Fin g → F) : tv v *ᵥ x = spw v x • v := by
  funext i
  simp only [tv, spw, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tv_mul_tv (v : Fin g ⊕ Fin g → F) : tv v * tv v = 0 := by
  apply matrix_eq_of_forall_mulVec_eq
  intro x
  rw [← mulVec_mulVec, infinitesimalTransvection_mulVec v x, mulVec_smul, infinitesimalTransvection_mulVec v v, symplecticForm_self₂, zero_smul, smul_zero, zero_mulVec]

theorem tv_mul_mul_tv (v : Fin g ⊕ Fin g → F) (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) :
    tv v * A * tv v = spw v (A *ᵥ v) • tv v := by
  apply matrix_eq_of_forall_mulVec_eq
  intro x
  simp only [← mulVec_mulVec]
  rw [infinitesimalTransvection_mulVec v x, mulVec_smul, mulVec_smul, infinitesimalTransvection_mulVec v (A *ᵥ v), smul_smul, smul_mulVec, infinitesimalTransvection_mulVec v x, smul_smul, mul_comm]

end
end ProPGrothendieck.SurfaceGroupOuterActions.A
