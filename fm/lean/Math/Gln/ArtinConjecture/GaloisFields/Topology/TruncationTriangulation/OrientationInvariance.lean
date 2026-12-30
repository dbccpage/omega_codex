import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.HermitianAction
import Mathlib.LinearAlgebra.Determinant
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.OrientationInvariance
open ArtinGalois.Z ArtinGaloisProofs.z6quo
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def conjugationActionLinearMap (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H :=
  LinearMap.pi fun s => hermitianCongruence (g.val.map s.1) ∘ₗ LinearMap.proj s

theorem det_conjugationActionLinearMap_pos (g : GL (Fin N) K) : 0 < LinearMap.det (conjugationActionLinearMap X g) := by
  rw [conjugationActionLinearMap, LinearMap.det_pi]
  refine Finset.prod_pos fun s _ => ?_
  rw [det_hermitianCongruence]
  refine pow_pos (norm_pos_iff.2 ?_) _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 (g.isUnit.map Matrix.detMonoidHom).ne_zero

def coordE {d : ℕ} (o : Fin d ≃ X.ι) : X.H ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := x (o i).1 (o i).2.1 (o i).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f s a b := f (o.symm (s, a, b))
  left_inv x := by funext s a b; simp
  right_inv f := by funext i; simp

theorem orient_eq {d : ℕ} (o : Fin d ≃ X.ι) (t : Fin d → X.Z) :
    X.orient o t = ((SignType.sign ((Module.Basis.ofEquivFun (coordE X o)).det fun j => (t j).1) : SignType) : ℤ) := by
  rw [Module.Basis.det_apply]
  rfl

theorem orient_tr (o : Fin (Fintype.card X.ι) ≃ X.ι) (g : GL (Fin N) K) (t : Fin (Fintype.card X.ι) → X.Z) :
    X.orient o (ArtinGalois.SmallTriangulationOrientation.tr X g t) = X.orient o t := by
  have h : (fun j => (ArtinGalois.SmallTriangulationOrientation.tr X g t j).1) = conjugationActionLinearMap X g ∘ fun j => (t j).1 := rfl
  rw [orient_eq, orient_eq, h, Module.Basis.det_comp, sign_mul, sign_pos (det_conjugationActionLinearMap_pos X g), one_mul]

end ArtinGaloisProofs.OrientationInvariance

theorem ArtinGalois.SmallTriangulationOrientation.orientInv_holds : ArtinGalois.SmallTriangulationOrientation.OrientInv := by
  unfold ArtinGalois.SmallTriangulationOrientation.OrientInv
  intro K _ _ N X o g t
  exact ArtinGaloisProofs.OrientationInvariance.orient_tr X o g t
