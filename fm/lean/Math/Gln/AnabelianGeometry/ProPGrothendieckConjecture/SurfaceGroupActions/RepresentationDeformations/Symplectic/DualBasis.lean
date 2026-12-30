import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.Form

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {F : Type} [Field F] {g : ℕ} {s : Fin g → Prop}

theorem mem_sp_iff_transpose_mul_J (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) :
    A ∈ LieAlgebra.Symplectic.sp (Fin g) F ↔ Aᵀ * J (Fin g) F = J (Fin g) F * (-A) := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  rfl

theorem spw_mulVec_left_of_mem_sp {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hA : A ∈ LieAlgebra.Symplectic.sp (Fin g) F)
    (u x : Fin g ⊕ Fin g → F) : spw (A *ᵥ u) x = -spw u (A *ᵥ x) := by
  rw [mem_sp_iff_transpose_mul_J] at hA
  rw [spw, spw, ← transpose_mulVec_dotProduct, mulVec_mulVec u Aᵀ (J (Fin g) F), hA, ← mulVec_mulVec u (J (Fin g) F) (-A),
    neg_mulVec, mulVec_neg, neg_dotProduct, neg_neg]

theorem mem_sp_of_spw_skew_adjoint {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F}
    (h : ∀ u x, spw (A *ᵥ u) x = -spw u (A *ᵥ x)) : A ∈ LieAlgebra.Symplectic.sp (Fin g) F := by
  rw [mem_sp_iff_transpose_mul_J]
  apply matrix_eq_of_forall_mulVec_eq
  intro u
  apply eq_of_forall_dotProduct_eq
  intro x
  rw [← mulVec_mulVec u Aᵀ (J (Fin g) F), ← mulVec_mulVec u (J (Fin g) F) (-A), transpose_mulVec_dotProduct, neg_mulVec, mulVec_neg,
    neg_dotProduct]
  have := h u x
  simp only [spw] at this
  rw [this, neg_neg]

theorem mem_symplecticGroup_of_symplecticForm_mulVec {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F}
    (h : ∀ u x, spw (A *ᵥ u) (A *ᵥ x) = spw u x) : A ∈ symplecticGroup (Fin g) F := by
  rw [SymplecticGroup.mem_iff']
  apply matrix_eq_of_forall_mulVec_eq
  intro u
  apply eq_of_forall_dotProduct_eq
  intro x
  rw [← mulVec_mulVec u (Aᵀ * J (Fin g) F) A, ← mulVec_mulVec (A *ᵥ u) Aᵀ (J (Fin g) F), transpose_mulVec_dotProduct]
  exact h u x

theorem tv_mem_sp (v : Fin g ⊕ Fin g → F) : tv v ∈ LieAlgebra.Symplectic.sp (Fin g) F := by
  apply mem_sp_of_spw_skew_adjoint
  intro u x
  rw [infinitesimalTransvection_mulVec, infinitesimalTransvection_mulVec, w_smul_l, w_smul_r, symplecticForm_antisymm u v]
  ring

theorem one_add_smul_tv_mem_symplecticGroup₂ (v : Fin g ⊕ Fin g → F) (c : F) : 1 + c • tv v ∈ symplecticGroup (Fin g) F := by
  apply mem_symplecticGroup_of_symplecticForm_mulVec
  intro u x
  simp only [add_mulVec, one_mulVec, smul_mulVec, infinitesimalTransvection_mulVec, w_add_l, w_add_r, w_smul_l, w_smul_r,
    symplecticForm_self₂, symplecticForm_antisymm u v]
  ring

theorem tv_zero₂ : tv (0 : Fin g ⊕ Fin g → F) = 0 := by
  simp [tv]

theorem supportedOnHandles_zero : sps s (0 : Fin g ⊕ Fin g → F) := fun _ h => absurd rfl h

theorem supportedOnHandles_add {u v : Fin g ⊕ Fin g → F} (hu : sps s u) (hv : sps s v) : sps s (u + v) := by
  intro i h
  rcases em (u i = 0) with h1 | h1
  · exact hv i (by simpa [h1] using h)
  · exact hu i h1

theorem supportedOnHandles_smul (c : F) {u : Fin g ⊕ Fin g → F} (hu : sps s u) : sps s (c • u) :=
  fun i h => hu i (right_ne_zero_of_mul h)

theorem supportedOnHandles_neg {u : Fin g ⊕ Fin g → F} (hu : sps s u) : sps s (-u) :=
  fun i h => hu i (by simpa using h)

theorem supportedOnHandles_sub {u v : Fin g ⊕ Fin g → F} (hu : sps s u) (hv : sps s v) : sps s (u - v) := by
  rw [sub_eq_add_neg]
  exact supportedOnHandles_add hu (supportedOnHandles_neg hv)

theorem supportedOnHandles_single {a : Fin g ⊕ Fin g} (h : s (a.elim id id)) (c : F) : sps s (Pi.single a c) := by
  intro i hi
  by_cases e : i = a
  · subst e
    exact h
  · simp [e] at hi

theorem su_tv {v : Fin g ⊕ Fin g → F} (hv : sps s v) : IsSupportedOnHandles s (tv v) := by
  intro i k h
  rw [tv, vecMulVec_apply] at h
  exact ⟨hv i (left_ne_zero_of_mul h), sps_J_mulVec hv k (right_ne_zero_of_mul h)⟩

theorem sps_mulVec_of_su {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hM : IsSupportedOnHandles s M) (x : Fin g ⊕ Fin g → F) :
    sps s (M *ᵥ x) := by
  intro i h
  simp only [mulVec, dotProduct] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hM i k (left_ne_zero_of_mul hk)).1

theorem su_add₂ {A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hA : IsSupportedOnHandles s A) (hB : IsSupportedOnHandles s B) : IsSupportedOnHandles s (A + B) := by
  intro i k h
  rcases em (A i k = 0) with h1 | h1
  · exact hB i k (by simpa [h1] using h)
  · exact hA i k h1

theorem su_neg₂ {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hA : IsSupportedOnHandles s A) : IsSupportedOnHandles s (-A) :=
  fun i k h => hA i k (by simpa using h)

theorem su_smul₂ (c : F) {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hA : IsSupportedOnHandles s A) : IsSupportedOnHandles s (c • A) :=
  fun i k h => hA i k (right_ne_zero_of_mul (by simpa using h))

theorem su_mul₂ {A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hA : IsSupportedOnHandles s A) (hB : IsSupportedOnHandles s B) : IsSupportedOnHandles s (A * B) := by
  intro i k h
  rw [mul_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨(hA i c (left_ne_zero_of_mul hc)).1, (hB c k (right_ne_zero_of_mul hc)).2⟩

theorem su_lie {A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hA : IsSupportedOnHandles s A) (hB : IsSupportedOnHandles s B) : IsSupportedOnHandles s ⁅A, B⁆ := by
  rw [Ring.lie_def, sub_eq_add_neg]
  exact su_add₂ (su_mul₂ hA hB) (su_neg₂ (su_mul₂ hB hA))

theorem ss_lie {A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hA : IsSymplecticSupportedOnHandles s A) (hB : IsSymplecticSupportedOnHandles s B) : IsSymplecticSupportedOnHandles s ⁅A, B⁆ :=
  ⟨LieSubalgebra.lie_mem _ hA.1 hB.1, su_lie hA.2 hB.2⟩

theorem ss_tv {v : Fin g ⊕ Fin g → F} (hv : sps s v) : IsSymplecticSupportedOnHandles s (tv v) := ⟨tv_mem_sp v, su_tv hv⟩

theorem exists_supportedOnHandles_symplecticForm_ne_zero {v : Fin g ⊕ Fin g → F} (hv : sps s v) (h0 : v ≠ 0) : ∃ w, sps s w ∧ spw v w ≠ 0 := by
  have hJ : J (Fin g) F *ᵥ v ≠ 0 := by
    intro h
    apply h0
    have := J_mulVec_J_mulVec₂ v
    rw [h, mulVec_zero] at this
    exact neg_eq_zero.mp this.symm
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hJ
  refine ⟨Pi.single b 1, supportedOnHandles_single (sps_J_mulVec hv b hb) 1, ?_⟩
  rw [spw, dotProduct_single, mul_one]
  exact hb

def spf (a : Fin g ⊕ Fin g) : Fin g ⊕ Fin g → F := -(J (Fin g) F *ᵥ Pi.single a 1)

theorem symplecticForm_dualBasis (a : Fin g ⊕ Fin g) (y : Fin g ⊕ Fin g → F) : spw (spf a) y = y a := by
  rw [spf, spw, mulVec_neg, J_mulVec_J_mulVec₂, neg_neg, single_dotProduct, one_mul]

theorem supportedOn_symplectic_dual_vector {a : Fin g ⊕ Fin g} (h : s (a.elim id id)) : sps s (spf a : Fin g ⊕ Fin g → F) :=
  supportedOnHandles_neg (sps_J_mulVec (supportedOnHandles_single h 1))

end
end ProPGrothendieck.SurfaceGroupOuterActions.A
