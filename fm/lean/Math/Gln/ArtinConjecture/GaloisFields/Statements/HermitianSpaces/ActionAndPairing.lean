import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.ChartActions
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K
open scoped ComplexOrder Real Classical
namespace ArtinGalois.T.Herm
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] [DecidableEq n]
  {X : CMTypeData k p} (W : Herm n X)

def T1_rhoMulAt : Prop :=
  ∀ x y : n → k, (W.rho x).comp (W.rho y) = Complex.exp (-(π * Complex.I * (W.pair x y : ℂ))) • W.rho (x + y)

def T1_pairImAt : Prop := ∀ x y : n → k, (ArtinSoluble.Z.K.herm W.H (emb X.Φ x) (emb X.Φ y)).im = W.pair x y

def T1_moveChartAt : Prop := ∀ (g : W.U) (i : TChart n X), (IsChart i → IsChart (W.moveChart g i)) ∧
  (AtZero i → AtZero (W.moveChart g i))

def T1_coverAt : Prop := ∀ Λ : Submodule (𝓞 k) (n → k), IsLattice n Λ → ∀ z ∈ tors (cLat n X Λ),
  ∃ i : TChart n X, IsChart i ∧ i.Λ = Λ ∧ ‖X.ι (normalisedValue i.H₀ i.θ z)‖ = 1

def T1_vanishAt : Prop := ∀ Λ : Submodule (𝓞 k) (n → k), IsLattice n Λ → W.IsEven Λ →
  ∀ d ≠ W.index, W.ZAt Λ d ≤ W.BAt Λ d

def T1_rankAt : Prop := ∀ Λ : Submodule (𝓞 k) (n → k), IsLattice n Λ → W.IsEven Λ →
  Module.Free (complexPadicIntegers X.ι) (W.HAt Λ W.index) ∧ Module.Finite (complexPadicIntegers X.ι) (W.HAt Λ W.index) ∧
  Module.finrank (complexPadicIntegers X.ι) (W.HAt Λ W.index) ^ 2 = Λ.toAddSubgroup.relIndex (W.dual Λ)

def T1_freeAt : Prop := Module.Free (complexPadicIntegers X.ι) W.ω

def evD (i₀ : TChart n X) (d : ℕ) (c : Coch n X) (γ : Fin (d + 1) → W.U) : ℂ :=
  c (List.ofFn fun t => W.moveChart (γ t) i₀) 0

def T1_evIntAt : Prop := ∀ (i₀ : TChart n X) (d : ℕ) (c : Coch n X) (γ : Fin (d + 1) → W.U),
  AtZero i₀ → W.IsCoch d c → ‖X.ι (W.evD i₀ d c γ)‖ ≤ 1

def T1_evChainAt : Prop := ∀ (i₀ : TChart n X) (d : ℕ) (c : Coch n X) (γ : Fin (d + 2) → W.U), AtZero i₀ →
  W.evD i₀ (d + 1) (dC c) γ = ∑ t : Fin (d + 2), (-1 : ℂ) ^ (t : ℕ) * W.evD i₀ d c (γ ∘ t.succAbove)

def T1_evEquivAt : Prop := ∀ (i₀ : TChart n X) (d : ℕ) (c : Coch n X) (g : W.U) (γ : Fin (d + 1) → W.U),
  W.evD i₀ d (W.geoCut g c) (fun t => g * γ t) = W.evD i₀ d c γ

def T1_vanishAllAt : Prop := ∀ d ≠ W.index, W.Z d ≤ W.B d

def prism (i₀ i₁ : TChart n X) (d : ℕ) (c : Coch n X) (δ : Fin d → W.U) : ℂ :=
  ∑ k : Fin d, (-1 : ℂ) ^ (k : ℕ) * c (List.ofFn fun t : Fin (d + 1) =>
    if h : (t : ℕ) ≤ k then W.moveChart (δ ⟨t, by omega⟩) i₀ else W.moveChart (δ ⟨t - 1, by omega⟩) i₁) 0

def T1_thetaBaseAt : Prop := ∀ (i₀ i₁ : TChart n X), AtZero i₀ → AtZero i₁ → ∃ ε ε' : ℂ, (ε = 1 ∨ ε = -1) ∧
  (ε' = 1 ∨ ε' = -1) ∧ ∀ (d : ℕ) (c : Coch n X) (γ : Fin (d + 1) → W.U),
    W.evD i₀ d c γ - W.evD i₁ d c γ = ε * ∑ t : Fin (d + 1), (-1 : ℂ) ^ (t : ℕ) * W.prism i₀ i₁ d c (γ ∘ t.succAbove) +
      ε' * W.prism i₀ i₁ (d + 1) (dC c) γ

def T1_prismAt : Prop := ∀ (i₀ i₁ : TChart n X) (d : ℕ) (c : Coch n X), AtZero i₀ → AtZero i₁ → W.IsCoch d c →
  (∀ δ, ‖X.ι (W.prism i₀ i₁ (d + 1) c δ)‖ ≤ 1) ∧
  ∀ (g : W.U) (δ : Fin (d + 1) → W.U), W.prism i₀ i₁ (d + 1) (W.geoCut g c) (fun t => g * δ t) = W.prism i₀ i₁ (d + 1) c δ

def T1_rhoZAt : Prop := ∀ x : n → k, (∀ f ∈ W.Z W.index, W.rhoCut x f ∈ W.Z W.index) ∧
  ∀ f ∈ W.Z W.index, f ∈ W.B W.index → W.rhoCut x f ∈ W.B W.index

def T1_geoZAt : Prop := ∀ g : W.U, (∀ f ∈ W.Z W.index, W.geoCut g f ∈ W.Z W.index) ∧
  ∀ f ∈ W.Z W.index, f ∈ W.B W.index → W.geoCut g f ∈ W.B W.index

def T1_smoothAt : Prop := ∀ φ : W.ω, ∃ Λ, IsLattice n Λ ∧ W.IsEven Λ ∧ W.Fixed Λ φ

def T1_heisAt : Prop := ∀ x y : n → k, ∃ u : complexPadicIntegers X.ι, (u : ℂ) = Complex.exp (-(π * Complex.I * (W.pair x y : ℂ))) ∧
  W.rhoOnOmega x ∘ₗ W.rhoOnOmega y = u • W.rhoOnOmega (x + y)

def T1_geoAt : Prop := (∀ g h : W.U, W.geometricActionOnOmega (g * h) = W.geometricActionOnOmega g ∘ₗ W.geometricActionOnOmega h) ∧ W.geometricActionOnOmega 1 = LinearMap.id ∧
  ∀ (g : W.U) (x : n → k), W.geometricActionOnOmega g ∘ₗ W.rhoOnOmega x = W.rhoOnOmega (g.1.1 *ᵥ x) ∘ₗ W.geometricActionOnOmega g

end ArtinGalois.T.Herm

namespace ArtinGalois.T
open ArtinSoluble.Z.K
def T1_rhoMul : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_rhoMulAt

def T1_pairIm : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_pairImAt

def T1_moveChart : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_moveChartAt

def T1_cover : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p), Herm.T1_coverAt (n := n) (X := X)

def T1_vanish : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_vanishAt

def T1_rank : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_rankAt

def T1_free : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_freeAt

def T1_evInt : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_evIntAt

def T1_evChain : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_evChainAt

def T1_evEquiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_evEquivAt

def T1_thetaBase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_thetaBaseAt

def T1_prism : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_prismAt

def T1_rhoZ : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_rhoZAt

def T1_geoZ : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_geoZAt

def T1_smooth : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_smoothAt

def T1_heis : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_heisAt

def T1_geo : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_geoAt
def T1_vanishAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (n : Type) [Fintype n]
  [DecidableEq n] (X : CMTypeData k p) (W : Herm n X), W.T1_vanishAllAt
end ArtinGalois.T
