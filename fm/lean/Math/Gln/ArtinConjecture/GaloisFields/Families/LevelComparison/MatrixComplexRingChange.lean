import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.RestrictionOfScalars
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixHomotopy
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam Matrix
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {A S R : Type} [CommRing A] [CommRing S] [CommRing R] (g : A →+* S) (φ : S →+* R)

theorem map_mulVec_comp {m k : Type} [Fintype k] (M : Matrix m k A) (x : k → S) :
    (fun j => φ ((M.map g *ᵥ x) j)) = M.map (φ.comp g) *ᵥ (fun j => φ (x j)) := by
  funext j
  rw [RingHom.map_mulVec, Matrix.map_map]
  rfl

variable (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A)
  (hS : ∀ i, (d (i + 1)).map g * (d i).map g = 0) (hR : ∀ i, (d (i + 1)).map (φ.comp g) * (d i).map (φ.comp g) = 0)

def compForwardLinearMap (i : ℕ) : ↑((toCC rk (fun i => (d i).map g) hS).X i) →ₗ[S]
    ↑(((rsC φ).obj (toCC rk (fun i => (d i).map (φ.comp g)) hR)).X i) where
  toFun x := (show Fin (rk i) → R from fun j => φ ((x : Fin (rk i) → S) j))
  map_add' x y := by funext j; exact map_add φ _ _
  map_smul' r x := by funext j; exact map_mul φ _ _

variable {φ}
def compInverseLinearMap (hφ : Function.Bijective φ) (i : ℕ) : ↑(((rsC φ).obj (toCC rk (fun i => (d i).map (φ.comp g)) hR)).X i) →ₗ[S]
    ↑((toCC rk (fun i => (d i).map g) hS).X i) where
  toFun x := (show Fin (rk i) → S from fun j => (RingEquiv.ofBijective φ hφ).symm ((x : Fin (rk i) → R) j))
  map_add' x y := by funext j; exact map_add _ _ _
  map_smul' r x := by
    funext j
    change (RingEquiv.ofBijective φ hφ).symm (φ r * (x : Fin (rk i) → R) j) = r * (RingEquiv.ofBijective φ hφ).symm ((x : Fin (rk i) → R) j)
    rw [map_mul]
    congr 1
    exact (RingEquiv.ofBijective φ hφ).symm_apply_apply r
variable (φ)

def ringChangeForward : toCC rk (fun i => (d i).map g) hS ⟶ (rsC φ).obj (toCC rk (fun i => (d i).map (φ.comp g)) hR) where
  f i := let h := ModuleCat.ofHom (compForwardLinearMap g φ rk d hS hR i); h
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    ext x
    change dd (toCC rk (fun i => (d i).map (φ.comp g)) hR) i (i + 1) (compForwardLinearMap g φ rk d hS hR i x) =
      compForwardLinearMap g φ rk d hS hR (i + 1) (dd (toCC rk (fun i => (d i).map g) hS) i (i + 1) x)
    erw [differential_toCochainComplex, differential_toCochainComplex]
    exact (map_mulVec_comp g φ (d i) x).symm

variable {φ}
def ringChangeInverse (hφ : Function.Bijective φ) :
    (rsC φ).obj (toCC rk (fun i => (d i).map (φ.comp g)) hR) ⟶ toCC rk (fun i => (d i).map g) hS where
  f i := let h := ModuleCat.ofHom (compInverseLinearMap g rk d hS hR hφ i); h
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    ext x
    change dd (toCC rk (fun i => (d i).map g) hS) i (i + 1) (compInverseLinearMap g rk d hS hR hφ i x) =
      compInverseLinearMap g rk d hS hR hφ (i + 1) (dd (toCC rk (fun i => (d i).map (φ.comp g)) hR) i (i + 1) x)
    erw [differential_toCochainComplex, differential_toCochainComplex]
    change ((d i).map g *ᵥ fun j => (RingEquiv.ofBijective φ hφ).symm ((x : Fin (rk i) → R) j)) =
      (fun j => (RingEquiv.ofBijective φ hφ).symm (((d i).map (φ.comp g) *ᵥ (x : Fin (rk i) → R)) j))
    symm
    have e := map_mulVec_comp g φ (d i) (fun j => (RingEquiv.ofBijective φ hφ).symm ((x : Fin (rk i) → R) j))
    have ex : (fun j => φ ((RingEquiv.ofBijective φ hφ).symm ((x : Fin (rk i) → R) j))) = (x : Fin (rk i) → R) := by
      funext j; exact (RingEquiv.ofBijective φ hφ).apply_symm_apply _
    rw [ex] at e
    rw [← e]
    funext j
    exact (RingEquiv.ofBijective φ hφ).symm_apply_apply _

theorem ringChangeForward_comp_inverse (hφ : Function.Bijective φ) : ringChangeForward g φ rk d hS hR ≫ ringChangeInverse g rk d hS hR hφ = 𝟙 _ := by
  ext i x
  funext j
  change (RingEquiv.ofBijective φ hφ).symm (φ ((x : Fin (rk i) → S) j)) = (x : Fin (rk i) → S) j
  exact (RingEquiv.ofBijective φ hφ).symm_apply_apply ((x : Fin (rk i) → S) j)

theorem ringChangeInverse_comp_forward (hφ : Function.Bijective φ) : ringChangeInverse g rk d hS hR hφ ≫ ringChangeForward g φ rk d hS hR = 𝟙 _ := by
  ext i x
  funext j
  change φ ((RingEquiv.ofBijective φ hφ).symm ((x : Fin (rk i) → R) j)) = (x : Fin (rk i) → R) j
  exact (RingEquiv.ofBijective φ hφ).apply_symm_apply ((x : Fin (rk i) → R) j)

variable (φ)
theorem matrixHom_comp_ringChangeForward (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (htS : IsChain (fun i => (d i).map g) (fun i => (t i).map g))
    (htR : IsChain (fun i => (d i).map (φ.comp g)) (fun i => (t i).map (φ.comp g))) :
    toCCHom rk _ hS (fun i => (t i).map g) htS ≫ ringChangeForward g φ rk d hS hR =
      ringChangeForward g φ rk d hS hR ≫ (rsC φ).map (toCCHom rk _ hR (fun i => (t i).map (φ.comp g)) htR) := by
  ext i x
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    Functor.mapHomologicalComplex_map_f]
  change (fun j => φ (((t i).map g *ᵥ x) j)) = ((t i).map (φ.comp g) *ᵥ fun j => φ (x j))
  exact map_mulVec_comp g φ (t i) x

end ArtinGaloisProofs.ResCorHomologicalComparison
