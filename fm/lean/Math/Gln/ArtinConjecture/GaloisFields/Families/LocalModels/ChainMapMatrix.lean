import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainMapMatrix
open ArtinGalois.Fam
section gen
variable {A : Type} [CommRing A] {rk rk' rk'' : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} {dd : ∀ i, d (i + 1) * d i = 0}
  {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A} {dd' : ∀ i, d' (i + 1) * d' i = 0}
  {d'' : ∀ i, Matrix (Fin (rk'' (i + 1))) (Fin (rk'' i)) A} {dd'' : ∀ i, d'' (i + 1) * d'' i = 0}
def tmX {i j : ℕ} (φ : (toCC rk d dd).X i ⟶ (toCC rk' d' dd').X j) : Matrix (Fin (rk' j)) (Fin (rk i)) A :=
  LinearMap.toMatrix' (R := A) (φ.hom : (Fin (rk i) → A) →ₗ[A] (Fin (rk' j) → A))
theorem matrixOfHom_comp {i j k : ℕ} (φ : (toCC rk d dd).X i ⟶ (toCC rk' d' dd').X j)
    (ψ : (toCC rk' d' dd').X j ⟶ (toCC rk'' d'' dd'').X k) : tmX (φ ≫ ψ) = tmX ψ * tmX φ :=
  LinearMap.toMatrix'_comp (R := A) _ _
theorem matrixOfHom_injective {i j : ℕ} {φ ψ : (toCC rk d dd).X i ⟶ (toCC rk' d' dd').X j} (h : tmX φ = tmX ψ) : φ = ψ := by
  apply ModuleCat.hom_ext
  exact LinearMap.toMatrix'.injective h
theorem matrixOfHom_differential (i : ℕ) : tmX ((toCC rk d dd).d i (i + 1)) = d i := by
  have e : (toCC rk d dd).d i (i + 1) = ModuleCat.ofHom (d i).mulVecLin := by
    simp [toCC, CochainComplex.of_d]
    try rfl
  exact (congrArg tmX e).trans (LinearMap.toMatrix'_toLin' (d i))
def mat (f : toCC rk d dd ⟶ toCC rk' d' dd') (i : ℕ) : Matrix (Fin (rk' i)) (Fin (rk i)) A := tmX (f.f i)
theorem mat_comm (f : toCC rk d dd ⟶ toCC rk' d' dd') (i : ℕ) : d' i * mat f i = mat f (i + 1) * d i := by
  have h := congrArg tmX (f.comm i (i + 1))
  rw [matrixOfHom_comp, matrixOfHom_comp, matrixOfHom_differential, matrixOfHom_differential] at h
  exact h
theorem mat_hom (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (ht : IsChain d t) (i : ℕ) :
    mat (toCCHom rk d dd t ht) i = t i := by
  have e : (toCCHom rk d dd t ht).f i = ModuleCat.ofHom (t i).mulVecLin := by
    simp [toCCHom]
    try rfl
  exact (congrArg tmX e).trans (LinearMap.toMatrix'_toLin' (t i))
theorem mat_inj {f g : toCC rk d dd ⟶ toCC rk' d' dd'} (h : ∀ i, mat f i = mat g i) : f = g := by
  ext1 i
  exact matrixOfHom_injective (h i)
theorem isChain_mat (f : toCC rk d dd ⟶ toCC rk d dd) : IsChain d (mat f) := fun i => mat_comm f i
theorem toCCHom_mat (f : toCC rk d dd ⟶ toCC rk d dd) : toCCHom rk d dd (mat f) (isChain_mat f) = f :=
  mat_inj fun i => mat_hom _ _ i
end gen
end ArtinGaloisProofs.ChainMapMatrix
