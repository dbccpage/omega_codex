import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ComplexCompletion
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section

namespace ArtinGaloisProofs.ThetaRegularity
def archimedeanCoordinateHom {k : Type} [Field k] [NumberField k] [IsCMField k] (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ where
  toFun a := arE w (a.1 w)
  map_one' := by simp [ArtinGaloisProofs.ArchimedeanLieRegularity.fst_one_apply]
  map_mul' a b := by simp [ArtinGaloisProofs.ArchimedeanLieRegularity.fst_mul_apply]
  map_zero' := by simp [ArtinGaloisProofs.ArchimedeanLieRegularity.fst_zero_apply]
  map_add' a b := by simp [ArtinGaloisProofs.ArchimedeanLieRegularity.fst_add_apply]
def wordLettersAt {k : Type} [Field k] {N : ℕ} (m : List (ArtinGalois.AdelicMeasuresSpectralDensities.LieAlgebraBasisIndex k N)) (w : InfinitePlace k) :
    List (Matrix (Fin N) (Fin N) ℂ) :=
  m.foldr (fun a l => if a.1 = w then ArtinGalois.AdelicMeasuresSpectralDensities.LieAlgebraBasisIndex.X a :: l else l) []
def wordDerivAt {k : Type} [Field k] {N : ℕ} (m : List (ArtinGalois.AdelicMeasuresSpectralDensities.LieAlgebraBasisIndex k N)) (w : InfinitePlace k)
    (G : Matrix (Fin N) (Fin N) ℂ → ℂ) : Matrix (Fin N) (Fin N) ℂ → ℂ :=
  m.foldr (fun a f => if a.1 = w then rightLieDeriv (ArtinGalois.AdelicMeasuresSpectralDensities.LieAlgebraBasisIndex.X a) f else f) G
end ArtinGaloisProofs.ThetaRegularity

namespace ArtinGaloisProofs.ArchimedeanLieRegularity
open ArtinGaloisProofs.ThetaRegularity ArtinGalois.SliceCentralCharacter ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem wordDerivAt_eq (m : List (LieAlgebraBasisIndex k N)) (w : InfinitePlace k) (G : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    wordDerivAt m w G = iteratedRightLieDeriv (wordLettersAt m w) G := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    show (if a.1 = w then rightLieDeriv (LieAlgebraBasisIndex.X a) (wordDerivAt m w G) else wordDerivAt m w G) =
      iteratedRightLieDeriv (if a.1 = w then LieAlgebraBasisIndex.X a :: wordLettersAt m w else wordLettersAt m w) G
    split_ifs
    · rw [ih]; rfl
    · exact ih

theorem extensionEmbedding_completionEquiv_symm (w : InfinitePlace k) (z : ℂ) :
    InfinitePlace.Completion.extensionEmbedding w ((arE w).symm z) = z := (arE w).apply_symm_apply z
theorem fst_sub_apply (x y : RamanujanSelberg.Ad k) (w : InfinitePlace k) : (x - y).1 w = x.1 w - y.1 w := rfl
theorem archComponent_eq_map_archimedeanCoordinateHom (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : cI w s = s.val.map (archimedeanCoordinateHom w) := rfl
theorem archComponent_map_mul (w : InfinitePlace k) (x y : RamanujanSelberg.G k N) : cI w (x * y) = cI w x * cI w y := by
  rw [archComponent_eq_map_archimedeanCoordinateHom, archComponent_eq_map_archimedeanCoordinateHom, archComponent_eq_map_archimedeanCoordinateHom, Units.val_mul, Matrix.map_mul]
theorem archComponent_map_one (w : InfinitePlace k) : cI w (1 : RamanujanSelberg.G k N) = 1 := by
  rw [archComponent_eq_map_archimedeanCoordinateHom, Units.val_one]; exact Matrix.map_one _ (map_zero _) (map_one _)
theorem archComponent_map_inv (w : InfinitePlace k) (x : RamanujanSelberg.G k N) : cI w x⁻¹ = (cI w x)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← archComponent_map_mul, inv_mul_cancel, archComponent_map_one]
theorem archComponent_mem_invertibleMatrices (w : InfinitePlace k) (x : RamanujanSelberg.G k N) : cI w x ∈ invertibleMatrices₂ N := by
  show IsUnit (cI w x).det
  refine Matrix.isUnit_det_of_right_inverse (B := cI w x⁻¹) ?_
  rw [← archComponent_map_mul, mul_inv_cancel, archComponent_map_one]
theorem continuous_archComponent₂ (w : InfinitePlace k) : Continuous fun x : RamanujanSelberg.G k N => cI w x := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hv : Continuous fun x : RamanujanSelberg.G k N => (x : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := Units.continuous_val
  exact (continuous_completionEquivComplex w).comp ((continuous_apply w).comp (continuous_fst.comp (hv.matrix_elem i j)))
theorem archComponent_archInclusion (w w' : InfinitePlace k) (h : GL (Fin N) ℂ) :
    cI w' (complexPlaceInclusion₂ w h : RamanujanSelberg.G k N) = if w = w' then h.val else 1 := by
  ext i j
  by_cases hw : w = w'
  · subst hw
    rw [if_pos rfl]
    show arE w (((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j +
        adeleSingleInfinitePlace w ((arE w).symm ((h : Matrix (Fin N) (Fin N) ℂ) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j))).1 w) =
      (h : Matrix (Fin N) (Fin N) ℂ) i j
    rw [fst_add_apply, adeleSingleInfinitePlace_fst_self, map_add, RingEquiv.apply_symm_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [fst_one_apply, fst_zero_apply]
  · rw [if_neg hw]
    show arE w' (((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j +
        adeleSingleInfinitePlace w ((arE w).symm ((h : Matrix (Fin N) (Fin N) ℂ) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j))).1 w') =
      (1 : Matrix (Fin N) (Fin N) ℂ) i j
    have h0 : ∀ z, (adeleSingleInfinitePlace w z).1 w' = 0 := fun z => Pi.single_eq_of_ne (Ne.symm hw) z
    rw [fst_add_apply, h0, add_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [fst_one_apply, fst_zero_apply]
end ArtinGaloisProofs.ArchimedeanLieRegularity
