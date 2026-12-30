import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section gen
variable {R : Type} [CommRing R]
def toCC (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (dd : ∀ i, d (i + 1) * d i = 0) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of R (Fin (rk i) → R)) (fun i => ModuleCat.ofHom (d i).mulVecLin)
    (fun i => by rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, dd]; ext x; simp)
def toCCHom (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (dd : ∀ i, d (i + 1) * d i = 0)
    (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (ht : IsChain d t) : toCC rk d dd ⟶ toCC rk d dd :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (t i).mulVecLin)
    (fun i => by
      simp only [toCC, CochainComplex.of_d]
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ht i])
def fittingInvertiblePart {M : Type} [AddCommGroup M] [Module R M] (u : M →ₗ[R] M) : Submodule R M := ⨅ k : ℕ, LinearMap.range (u ^ k)
def fittingNilpotentPart {M : Type} [AddCommGroup M] [Module R M] (u : M →ₗ[R] M) : Submodule R M := ⨆ k : ℕ, LinearMap.ker (u ^ k)
def InvertibleNilpotentSummand (X : CochainComplex (ModuleCat R) ℕ) (ι κ : Type) (Uops : ι → (X ⟶ X)) (Nops : κ → (X ⟶ X)) (i : ℕ) :
    Submodule R (X.homology i) :=
  (⨅ j, fittingInvertiblePart (HomologicalComplex.homologyMap (Uops j) i).hom) ⊓ ⨅ j, fittingNilpotentPart (HomologicalComplex.homologyMap (Nops j) i).hom
def Matches (P X : CochainComplex (ModuleCat R) ℕ) (ι κ : Type) (Uops : ι → (X ⟶ X)) (Nops : κ → (X ⟶ X))
    (Ω : Type) (opP : Ω → (P ⟶ P)) (opX : Ω → (X ⟶ X)) : Prop :=
  ∃ f : P ⟶ X, (∀ i, Function.Injective (HomologicalComplex.homologyMap f i).hom ∧
      LinearMap.range (HomologicalComplex.homologyMap f i).hom = InvertibleNilpotentSummand X ι κ Uops Nops i) ∧
    ∀ ω, Nonempty (Homotopy (opP ω ≫ f) (f ≫ opX ω))
end gen
end ArtinGalois.Fam
