import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FundamentalClass
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SimplicialCycles
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Z
namespace Setup
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
abbrev VertexCochain (n : ℕ) : Type := FiniteAdelicGeneralLinear₂ K N → (Fin (n + 1) → X.H) → X.δ → ℂ
def straightSimplexDeRhamMap {n : ℕ} (η : X.ValuedDifferentialForm n) : X.VertexCochain n := fun a y =>
  ∫ t in Setup.simp n, η (X.pt y t) a (fun i => y i.succ - y 0)
def cap {n m : ℕ} (hm : n + m + 1 = Fintype.card X.ι) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (F : X.VertexCochain n) :
    X.SimplexChains m :=
  ch.sum fun σ k => Finsupp.single ((X.tag σ).out, fun b : Fin (m + 1) => (σ ⟨n + b.val, by have := b.isLt; omega⟩).1)
    ((k : ℂ) • F (X.tag σ).out (fun a : Fin (n + 1) => (σ ⟨a.val, by have := a.isLt; omega⟩).1))
end Setup
def CapPoincareDuality : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) (o₀ : Fin (Fintype.card X₀.ι) ≃ X₀.ι),
  ∃ ε : ℤˣ, ∀ (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (hm : X.q + X.q' + 1 = Fintype.card X.ι), Fix X X₀ →
    HEq o o₀ → ∀ (D : Set X.Z) (η : X.ValuedDifferentialForm X.q) (c : ℝ) ch, X.IsStrictFundamentalDomain D →
    X.Closed false η → X.Std → (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) →
    X.IsFund o c ch → X.IsPoincareDual D η ((ε : ℤ) • X.cap hm ch (X.straightSimplexDeRhamMap η))
def DeRhamCochainIsCocycle : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (dual : Bool) (n : ℕ) (η : X.ValuedDifferentialForm n),
  X.Closed0 dual η → ∀ a (y : Fin (n + 2) → X.H), (∀ i, y i ∈ X.cone) →
    ∑ k : Fin (n + 2), ((-1 : ℂ) ^ k.val) • X.straightSimplexDeRhamMap η a (y ∘ k.succAbove) = 0
def CapCyc : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)
  (hm : X.q + X.q' + 1 = Fintype.card X.ι) (η : X.ValuedDifferentialForm X.q) (c : ℝ) ch, X.Closed false η →
    X.Std → (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) →
    X.IsFund o c ch → X.Cycle false (X.cap hm ch (X.straightSimplexDeRhamMap η))
def CupCone : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) (o₀ : Fin (Fintype.card X₀.ι) ≃ X₀.ι),
  ∃ ε : ℤˣ, ∀ (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (hm : X.q + X.q' + 1 = Fintype.card X.ι), Fix X X₀ →
    HEq o o₀ → ∀ (D : Set X.Z) (η : X.ValuedDifferentialForm X.q) (c : ℝ) ch, X.IsStrictFundamentalDomain D →
    X.Closed false η → X.Std → (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) →
    X.IsFund o c ch → ∀ β, X.Closed0 true β → X.pair D β η = ((ε : ℤ) : ℂ) * X.simplexChainIntegral β (X.cap hm ch (X.straightSimplexDeRhamMap η))
def CapCycJ : Prop := DeRhamCochainIsCocycle → CapCyc
def CapPoincareDualityOfCupCone : Prop := CapCyc → CupCone → CapPoincareDuality
end ArtinGalois.Z
