import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix TensorProduct
noncomputable section
namespace ArtinGalois.SchwartzMatrixEquivariantMap
variable {x : LocalCorrespondence.LF} {n : ℕ}
def MatrixSchwartzSpace (x : LocalCorrespondence.LF) (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) x.K → ℂ) where
  carrier := {Φ | IsLocallyConstant Φ ∧ HasCompactSupport Φ}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨h.1.comp fun z => c * z, h.2.smul_left⟩
def lt (g : x.G n) (Φ : Matrix (Fin n) (Fin n) x.K → ℂ) : Matrix (Fin n) (Fin n) x.K → ℂ := fun l => Φ (g⁻¹.val * l)
structure Gen (R : Type) [CommRing R] [Algebra ℂ R] (X : Type) [AddCommGroup X] [Module R X] (ψ : x.Kˣ →* Rˣ) : Prop where
  smooth : ∃ U : Subgroup x.Kˣ, IsOpen (U : Set x.Kˣ) ∧ ∀ u ∈ U, ψ u = 1
  gen : ∀ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ → ∀ P : Polynomial ℂ, P ≠ 0 →
    Function.Injective fun m : X => (P.map (algebraMap ℂ R)).eval (ψ ϖ : R) • m
def act (σ : LocalCorrespondence.Irr x n) {R : Type} [CommRing R] [Algebra ℂ R] {X : Type} [AddCommGroup X] [Module R X] [Module ℂ X]
    [IsScalarTower ℂ R X] (ψ : x.Kˣ →* Rˣ) (g : x.G n) : σ.V ⊗[ℂ] X →ₗ[ℂ] σ.V ⊗[ℂ] X :=
  TensorProduct.map (σ.π g) ((LinearMap.lsmul R X ((ψ (GeneralLinearGroup.det g) : Rˣ) : R)).restrictScalars ℂ)
def L5 : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (R : Type) [CommRing R] [Algebra ℂ R] (X : Type)
  [AddCommGroup X] [Module R X] [Module ℂ X] [IsScalarTower ℂ R X] (ψ : x.Kˣ →* Rˣ), Gen R X ψ →
  ∀ (zero : Bool) (T : (Matrix (Fin n) (Fin n) x.K → ℂ) →ₗ[ℂ] σ.V ⊗[ℂ] X),
    let A : Set (Matrix (Fin n) (Fin n) x.K → ℂ) := {Φ | Φ ∈ MatrixSchwartzSpace x n ∧ (zero = true → Φ 0 = 0)}
    (∀ g, ∀ Φ ∈ A, T (lt g Φ) = act σ ψ g (T Φ)) →
    (∀ Φ ∈ A, (∀ l, Φ l ≠ 0 → IsUnit l.det) → T Φ = 0) → ∀ Φ ∈ A, T Φ = 0
end ArtinGalois.SchwartzMatrixEquivariantMap
