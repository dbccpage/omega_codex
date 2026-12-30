import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.CoinvariantStatements
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.T

def LiftIn : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A)
  (K : ∀ (σ : S) (b : ℕ), Submodule (O X) ((D W E.l (E.𝕏 σ)).X b ⊗[O X] A)) (d : ℕ) (φ : E.Cω),
  E.IsEquivariantIsotropicSystem → E.𝔹.Free G → E.IsOmegaCocycle d φ →
  (∀ σ ∈ E.𝔹.ok, ∀ τ, E.𝔹.bd σ τ ≠ 0 → ∀ b, ∀ x ∈ K τ b, (trD W W E.l 1 (E.𝕏 τ) (E.𝕏 σ) b).rTensor A x ∈ K σ b) →
  (∀ (g : G), ∀ σ ∈ E.𝔹.ok, ∀ b, ∀ x ∈ K σ b,
    TensorProduct.map (trD W W E.l (E.u g⁻¹).1.1 (E.𝕏 σ) (E.𝕏 (g • σ)) b) (E.ρ g) x ∈ K (g • σ) b) →
  (∀ σ ∈ E.𝔹.ok, ∀ b < W.index, ∀ t : E.TensorCochains, t σ b ∈ K σ b → E.tensorCochainDifferential t σ (b + 1) = 0 →
    ∃ t' : E.TensorCochains, (∀ b', t' σ b' ∈ K σ b') ∧ E.tensorCochainDifferential t' σ b = t σ b) →
  (∀ σ ∈ E.𝔹.ok, ∀ z, (IsotropicCocycles.inc W E.l (E.𝕏 σ)).rTensor A z ∈ K σ W.index → (IsotropicCocycles.cls W E.l (E.𝕏 σ)).rTensor A z = 0 →
    ∃ t' : E.TensorCochains, (∀ b', t' σ b' ∈ K σ b') ∧ E.tensorCochainDifferential t' σ W.index = (IsotropicCocycles.inc W E.l (E.𝕏 σ)).rTensor A z) →
  (∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d → ∃ z, (IsotropicCocycles.inc W E.l (E.𝕏 σ)).rTensor A z ∈ K σ W.index ∧
    (IsotropicCocycles.cls W E.l (E.𝕏 σ)).rTensor A z = φ σ) →
  ∃ t : E.TensorCochains, E.IsLift d φ t ∧ ∀ σ ∈ E.𝔹.ok, ∀ b, t σ b ∈ K σ b

def N_LiftIn : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → PullC → DFacts → CoinvariantCovariance → LiftIn

def N_RelExists2 : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → DFacts → LiftIn → RelExists

end ArtinGalois.SmoothComplexQuotients
