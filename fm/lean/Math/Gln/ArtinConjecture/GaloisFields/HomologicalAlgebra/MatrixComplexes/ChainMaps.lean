import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.LeftHomology
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.FittingConjugation
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.RingIsomorphismTransport
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.Homotopies
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section glue
variable {R : Type} [CommRing R] {rk rk' : ℕ → ℕ}

theorem toCCHom_f_apply (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (dd : ∀ i, d (i + 1) * d i = 0)
    (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (ht : IsChain d t) (i : ℕ) (x : Fin (rk i) → R) :
    ((toCCHom rk d dd t ht).f i).hom x = t i *ᵥ x := by
  simp [toCCHom]
  rfl

theorem isCM_hmx {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R} {dd' : ∀ i, d' (i + 1) * d' i = 0}
    (h : toCC rk d dd ⟶ toCC rk' d' dd') : IsCM d d' (fun i => hmx (h.f i)) := by
  intro i
  apply mat_ext
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmx_mulVec, hmx_mulVec]
  have hc := congrArg (fun g => g.hom x) (h.comm i (i + 1))
  have e1 : (((toCC rk d dd).d i (i + 1)) ≫ h.f (i + 1)).hom x = (h.f (i + 1)).hom (d i *ᵥ x) :=
    congrArg _ (matrixComplex_d_apply d dd i x)
  have e2 : (h.f i ≫ (toCC rk' d' dd').d i (i + 1)).hom x = d' i *ᵥ (h.f i).hom x :=
    matrixComplex_d_apply d' dd' i _
  exact e2.symm.trans (hc.trans e1)
end glue
end ArtinGaloisProofs.FiniteModelGluing
