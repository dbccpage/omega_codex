import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.SpannedCharts
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.T

section Defs
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] [DecidableEq n] {X : CMTypeData k p}
  {W : Herm n X} {S G A : Type} [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A)
  {Bm : Type} [AddCommGroup Bm] [Module (O X) Bm] (ρB : Representation (O X) G Bm)
namespace Setup

variable (Bm) in
abbrev LCω : Type := ∀ σ : S, Bm →ₗ[O X] ωX W E.l (E.𝕏 σ) ⊗[O X] A
variable (Bm) in
abbrev HomValuedCochain : Type := ∀ (σ : S) (b : ℕ), Bm →ₗ[O X] (D W E.l (E.𝕏 σ)).X b ⊗[O X] A

def IsRelativeEquivariantCochain (d : ℕ) (φ : E.LCω Bm) : Prop := ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d → (σ ∈ E.Off → φ σ = 0) ∧
  ∀ g : G, φ (g • σ) ∘ₗ ρB g = TensorProduct.map (trω W W E.l (E.u g⁻¹).1.1 (E.𝕏 σ) (E.𝕏 (g • σ))) (E.ρ g) ∘ₗ φ σ

def IsHomOmegaCocycle (d : ℕ) (φ : E.LCω Bm) : Prop :=
  E.IsRelativeEquivariantCochain ρB d φ ∧ ∀ x, ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + 1 → E.δω (fun τ => φ τ x) σ = 0

structure IsHomValuedLift (d : ℕ) (φ : E.LCω Bm) (t : E.HomValuedCochain Bm) : Prop where
  rel : ∀ σ ∈ E.𝔹.ok, ∀ b ≤ W.index, E.𝔹.dim σ + b = d + W.index → (σ ∈ E.Off → t σ b = 0) ∧ ∀ g : G,
    t (g • σ) b ∘ₗ ρB g = TensorProduct.map (trD W W E.l (E.u g⁻¹).1.1 (E.𝕏 σ) (E.𝕏 (g • σ)) b) (E.ρ g) ∘ₗ t σ b
  top : ∀ x, ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d → ∃ z : IsotropicCocycles W E.l (E.𝕏 σ) ⊗[O X] A,
    (IsotropicCocycles.inc W E.l (E.𝕏 σ)).rTensor A z = t σ W.index x ∧ (IsotropicCocycles.cls W E.l (E.𝕏 σ)).rTensor A z = φ σ x
  homValuedCocycle₂ : ∀ x, ∀ σ ∈ E.𝔹.ok, ∀ b ≤ W.index, E.𝔹.dim σ + b = d + W.index + 1 →
    E.δD (fun τ b => t τ b x) σ b + (-1 : ℤ) ^ E.𝔹.dim σ • E.tensorCochainDifferential (fun τ b => t τ b x) σ b = 0

def LTheta (d : ℕ) (φ : E.LCω Bm) (β : S → Bm →ₗ[O X] A) : Prop := ∃ t : E.HomValuedCochain Bm, E.IsHomValuedLift ρB d φ t ∧
  ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + W.index → ∀ x,
    β σ x = TensorProduct.lid (O X) A ((evO W E.l (E.𝕏 σ)).rTensor A (t σ 0 x))
end Setup
end Defs

def LExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A)
  (Bm : Type) [AddCommGroup Bm] [Module (O X) Bm] (ρB : Representation (O X) G Bm) (d : ℕ) (φ : E.LCω Bm),
  Module.Projective (O X) Bm → E.IsEquivariantIsotropicSystem → E.𝔹.Free G → E.IsHomOmegaCocycle ρB d φ → ∃ β, E.LTheta ρB d φ β

def HomValuedCocycle : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A)
  (Bm : Type) [AddCommGroup Bm] [Module (O X) Bm] (ρB : Representation (O X) G Bm) (d : ℕ) (φ : E.LCω Bm) (β : S → Bm →ₗ[O X] A),
  E.IsEquivariantIsotropicSystem → E.LTheta ρB d φ β → E.IsHomOmegaCocycle ρB d φ ∧ E.𝔹.IsRel G (ρB.linHom E.ρ) E.Off (d + W.index) β ∧
    (∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + W.index + 1 → E.𝔹.δ β σ = 0) ∧
    ∀ (c : O X) φ' β', E.LTheta ρB d φ' β' → E.LTheta ρB d (fun σ => φ σ + c • φ' σ) (β + c • β')

def HomValuedCoboundary : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A)
  (Bm : Type) [AddCommGroup Bm] [Module (O X) Bm] (ρB : Representation (O X) G Bm) (d : ℕ) (φ χ : E.LCω Bm) (β : S → Bm →ₗ[O X] A),
  Module.Projective (O X) Bm → E.IsEquivariantIsotropicSystem → E.𝔹.Free G → E.IsRelativeEquivariantCochain ρB (d - 1) χ →
  (∀ x, ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d → φ σ x = E.δω (fun τ => χ τ x) σ) → E.LTheta ρB d φ β →
  ∃ η, E.𝔹.IsRel G (ρB.linHom E.ρ) E.Off (d + W.index - 1) η ∧ ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + W.index → β σ = E.𝔹.δ η σ

def HomValuedPullback : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n' : Type) [Fintype n'] [DecidableEq n'] (W' : Herm n' X) (l : ℕ) (M : Matrix n n' k)
  (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A]
  (S' G' A' : Type) [Group G'] [MulAction G' S'] [AddCommGroup A'] [Module (O X) A']
  (Bm Bm' : Type) [AddCommGroup Bm] [Module (O X) Bm] [AddCommGroup Bm'] [Module (O X) Bm']
  (𝔹 : Base S) (u : G →* W.U) (ρ : Representation (O X) G A) (𝕏 : S → Submodule k (n → k)) (Off : Set S)
  (𝔹' : Base S') (u' : G' →* W'.U) (ρ' : Representation (O X) G' A') (𝕏' : S' → Submodule k (n' → k)) (Off' : Set S')
  (ρB : Representation (O X) G Bm) (ρB' : Representation (O X) G' Bm')
  (f : G' →* G) (F : S' → S →₀ ℤ) (α : A →ₗ[O X] A') (ι : Bm' →ₗ[O X] Bm),
  let E : Setup W S G A := ⟨𝔹, u, ρ, l, 𝕏, Off⟩
  let E' : Setup W' S' G' A' := ⟨𝔹', u', ρ', l, 𝕏', Off'⟩
  E.IsEquivariantIsotropicSystem → E'.IsEquivariantIsotropicSystem → IsIsom W W' M → 𝔹.IsChain 𝔹' F → (∀ g, M * (u' g).1.1 = (u (f g)).1.1 * M) →
  (∀ g, α ∘ₗ ρ (f g) = ρ' g ∘ₗ α) → (∀ g, ι ∘ₗ ρB' g = ρB (f g) ∘ₗ ι) →
  (∀ g : G', ∀ σ ∈ 𝔹'.ok, F (g • σ) = (F σ).mapDomain (f g • ·)) →
  (∀ σ ∈ 𝔹'.ok, ∀ τ, F σ τ ≠ 0 → (𝕏 τ).comap M.mulVecLin ≤ 𝕏' σ ∧ (σ ∈ Off' → τ ∈ Off)) →
  ∀ (d : ℕ) (φ : E.LCω Bm) (β : S → Bm →ₗ[O X] A), E.LTheta ρB d φ β →
    E'.LTheta ρB' d (fun σ => (F σ).sum fun τ e => e • (TensorProduct.map (trω W W' l M (𝕏 τ) (𝕏' σ)) α ∘ₗ φ τ ∘ₗ ι))
      (fun σ => (F σ).sum fun τ e => e • (α ∘ₗ β τ ∘ₗ ι))

def HomValuedExteriorProduct : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) (l : ℕ)
  (G S₁ S₂ A₁ A₂ A : Type) [Group G] [MulAction G S₁] [MulAction G S₂] [AddCommGroup A₁] [Module (O X) A₁]
  [AddCommGroup A₂] [Module (O X) A₂] [AddCommGroup A] [Module (O X) A]
  (B₁ B₂ : Type) [AddCommGroup B₁] [Module (O X) B₁] [AddCommGroup B₂] [Module (O X) B₂]
  (𝔹₁ : Base S₁) (u₁ : G →* W₁.U) (ρ₁ : Representation (O X) G A₁) (𝕏₁ : S₁ → Submodule k (n₁ → k)) (Off₁ : Set S₁)
  (𝔹₂ : Base S₂) (u₂ : G →* W₂.U) (ρ₂ : Representation (O X) G A₂) (𝕏₂ : S₂ → Submodule k (n₂ → k)) (Off₂ : Set S₂)
  (u : G →* W.U) (ρ : Representation (O X) G A) (m : A₁ →ₗ[O X] A₂ →ₗ[O X] A)
  (r₁ : Representation (O X) G B₁) (r₂ : Representation (O X) G B₂),
  let E₁ : Setup W₁ S₁ G A₁ := ⟨𝔹₁, u₁, ρ₁, l, 𝕏₁, Off₁⟩
  let E₂ : Setup W₂ S₂ G A₂ := ⟨𝔹₂, u₂, ρ₂, l, 𝕏₂, Off₂⟩
  let E : Setup W (S₁ × S₂) G A := ⟨𝔹₁.prod 𝔹₂, u, ρ, l, fun σ => sumSub P₁ P₂ (𝕏₁ σ.1) (𝕏₂ σ.2), {σ | σ.1 ∈ Off₁ ∨ σ.2 ∈ Off₂}⟩
  E₁.IsEquivariantIsotropicSystem → E₂.IsEquivariantIsotropicSystem → IsSum W W₁ W₂ P₁ P₂ → (∀ g, P₁ * (u g).1.1 = (u₁ g).1.1 * P₁ ∧ P₂ * (u g).1.1 = (u₂ g).1.1 * P₂) →
  (∀ g a b, m (ρ₁ g a) (ρ₂ g b) = ρ g (m a b)) → E.IsEquivariantIsotropicSystem ∧
  ∀ (d₁ d₂ : ℕ) (φ₁ : E₁.LCω B₁) (β₁ : S₁ → B₁ →ₗ[O X] A₁) (φ₂ : E₂.LCω B₂) (β₂ : S₂ → B₂ →ₗ[O X] A₂),
    E₁.LTheta r₁ d₁ φ₁ β₁ → E₂.LTheta r₂ d₂ φ₂ β₂ →
    E.LTheta (r₁.tprod r₂) (d₁ + d₂)
      (fun σ => if 𝔹₁.dim σ.1 = d₁ then (-1 : ℤ) ^ (W₁.index * d₂) • (TensorProduct.map
        (TensorProduct.lift (omegaCoinvariantMul W W₁ W₂ P₁ P₂ l (𝕏₁ σ.1) (𝕏₂ σ.2) (sumSub P₁ P₂ (𝕏₁ σ.1) (𝕏₂ σ.2)))) (TensorProduct.lift m) ∘ₗ
        (TensorProduct.tensorTensorTensorComm (O X) _ _ _ _).toLinearMap ∘ₗ TensorProduct.map (φ₁ σ.1) (φ₂ σ.2)) else 0)
      (fun σ => if 𝔹₁.dim σ.1 = d₁ + W₁.index then TensorProduct.lift m ∘ₗ TensorProduct.map (β₁ σ.1) (β₂ σ.2) else 0)

def N_LExists : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → PullC → DFacts → CoinvariantCovariance → LExists
def HomValuedCocycleOfCoefficients : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → PullC → DFacts → CoinvariantCovariance → HomValuedCocycle
def HomValuedCoboundaryOfCovariance : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → PullC → DFacts → CoinvariantCovariance → HomValuedCoboundary
def HomValuedPullbackOfCovariance : Prop := SubquotientMapSpec → PullC → DFacts → CoinvariantCovariance → HomValuedPullback
def HomValuedExteriorProductOfProduct : Prop := SubquotientMapSpec → SubquotientMulSpec → PullC → SpannedCharts.SpannedExteriorProduct → DFacts → CoinvariantCovariance → CoinvariantProduct → HomValuedExteriorProduct

end ArtinGalois.SmoothComplexQuotients
