import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices

section chainHomotopic_sq_pow_smul
variable {R : Type} [CommRing R] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
  (dd : ∀ i, d (i + 1) * d i = 0)

def matrixHomotopyHom (H : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R) (i j : ℕ) :
    (toCC rk d dd).X i ⟶ (toCC rk d dd).X j :=
  if h : i = j + 1 then eqToHom (congrArg (toCC rk d dd).X h) ≫ ModuleCat.ofHom (H j).mulVecLin else 0

theorem matrixHomotopyHom_succ (H : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R) (j : ℕ) :
    matrixHomotopyHom rk d dd H (j + 1) j = ModuleCat.ofHom (H j).mulVecLin := by
  simp only [matrixHomotopyHom, dif_pos rfl, eqToHom_refl]
  exact Category.id_comp _

theorem homotopicMatricesChainHomotopy_holds : HomotopicMatricesChainHomotopy := by
  intro R _ rk d dd t t' ht ht' hH
  obtain ⟨H, h0, hs⟩ := hH
  refine ⟨{ hom := matrixHomotopyHom rk d dd H, zero := fun i j hij => ?_, comm := fun i => ?_ }⟩
  · unfold matrixHomotopyHom
    rw [dif_neg]
    rintro rfl
    exact hij rfl
  · rcases i with _ | i
    · rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, matrixHomotopyHom_succ]
      have e0 : (toCC rk d dd).d 0 (0 + 1) = ModuleCat.ofHom (d 0).mulVecLin := by
        exact CochainComplex.of_d (fun i => ModuleCat.of R (Fin (rk i) → R)) (fun i => ModuleCat.ofHom (d i).mulVecLin) 0
      rw [e0]
      have key : ∀ y : Fin (rk 0) → R, t 0 *ᵥ y = H 0 *ᵥ (d 0 *ᵥ y) + 0 + t' 0 *ᵥ y := fun y => by
        have := congrArg (fun M => M *ᵥ y) h0
        simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at this
        rw [add_zero, ← this]; abel
      ext x
      exact key x
    · rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex, matrixHomotopyHom_succ, matrixHomotopyHom_succ]
      have e1 : (toCC rk d dd).d i (i + 1) = ModuleCat.ofHom (d i).mulVecLin := by
        exact CochainComplex.of_d (fun i => ModuleCat.of R (Fin (rk i) → R)) (fun i => ModuleCat.ofHom (d i).mulVecLin) i
      have e2 : (toCC rk d dd).d (i + 1) (i + 1 + 1) = ModuleCat.ofHom (d (i + 1)).mulVecLin := by
        exact CochainComplex.of_d (fun i => ModuleCat.of R (Fin (rk i) → R)) (fun i => ModuleCat.ofHom (d i).mulVecLin) (i + 1)
      rw [e1, e2]
      have key : ∀ y : Fin (rk (i + 1)) → R,
          t (i + 1) *ᵥ y = H (i + 1) *ᵥ (d (i + 1) *ᵥ y) + d i *ᵥ (H i *ᵥ y) + t' (i + 1) *ᵥ y := fun y => by
        have := congrArg (fun M => M *ᵥ y) (hs i)
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at this
        rw [← sub_eq_iff_eq_add, this]; abel
      ext x
      exact key x
end chainHomotopic_sq_pow_smul
end ArtinGaloisProofs.LevelComplexHeckeMatrices
