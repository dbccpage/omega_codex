import Mathlib

noncomputable section

namespace PadicSections.G.ThetaVarieties

def IsQuadraticUnitsFunction {M Ω : Type} [AddCommGroup M] [Field Ω] (Q : M → Ωˣ) : Prop :=
  ∀ x a b c : M, Q (x + a + b + c) * Q (x + a) * Q (x + b) * Q (x + c) =
    Q (x + a + b) * Q (x + a + c) * Q (x + b + c) * Q x

structure Sp (Ω : Type) [Field Ω] where
  w : ValuationSubring Ω
  ρ : w →+* Ω
  loc : IsLocalHom ρ

def Sp.SpecializesTo₂ {Ω : Type} [Field Ω] (s : Sp Ω) (a b : Ω) : Prop :=
  ∃ h : a ∈ s.w, s.ρ ⟨a, h⟩ = b

def JointEigenspace₅ {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
    (T : G → V ≃ₗ[k] V) (W : AddSubgroup G) (α : G → k) : Submodule k V :=
  ⨅ a ∈ W, Module.End.eigenspace (T a : V →ₗ[k] V) (α a)

def HeisenbergEigenspaceStatement : Prop :=
  ∀ (k G V : Type) [Field k] [IsAlgClosed k] [AddCommGroup G] [Finite G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (e : G → G → kˣ) (T : G → V ≃ₗ[k] V),
  (Nat.card G : k) ≠ 0 → (∀ a, (∀ b, e a b = 1) → a = 0) →
  (∀ a b v, T a (T b v) = (e a b : k) • T b (T a v)) →
  (∀ a b, ∃ c : kˣ, ∀ v, T (a + b) v = (c : k) • T a (T b v)) →
  Module.finrank k V ^ 2 = Nat.card G → ∀ W : AddSubgroup G, (∀ a ∈ W, ∀ b ∈ W, e a b = 1) →
  (⨆ α, JointEigenspace₅ T W α) = ⊤ ∧ ∀ α, JointEigenspace₅ T W α ≠ ⊥ →
    Module.finrank k (JointEigenspace₅ T W α) * Nat.card W = Module.finrank k V ∧
    (∀ b, (JointEigenspace₅ T W α).map (T b : V →ₗ[k] V) = JointEigenspace₅ T W fun a => (e a b : k) * α a) ∧
    (∀ α', JointEigenspace₅ T W α' ≠ ⊥ → ∃ b, (JointEigenspace₅ T W α).map (T b : V →ₗ[k] V) = JointEigenspace₅ T W α') ∧
    ∀ U ≤ JointEigenspace₅ T W α, (∀ b, (∀ a ∈ W, e a b = 1) → U.map (T b : V →ₗ[k] V) ≤ U) → U = ⊥ ∨ U = JointEigenspace₅ T W α

def BoundedElementsStatement₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [CharP K p] [Field k] [Algebra K k]
    [IsAlgClosure K k], (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (S : Finset k) (δ : ℕ),
  {t : k | (minpoly K t).natDegree ≤ δ ∧ ∃ y₀ y₁ : k, y₀ ≠ 0 ∧ t * y₀ = y₁ ∧
    ∀ w : ValuationSubring k, (∃ γ ∈ S, w.valuation y₀ ≤ w.valuation γ) ∧
      ∃ γ ∈ S, w.valuation y₁ ≤ w.valuation γ}.Finite

def RingHomExtendsToSpecialization : Prop :=
  ∀ (Ω : Type) [Field Ω] (R : Subring Ω) (L' : Subfield Ω) (τ : R →+* Ω), IsAlgClosed L' →
    (∀ a, τ a ∈ L') → ∃ s : Sp Ω, (∀ a : R, s.SpecializesTo₂ a (τ a)) ∧ ∀ a b, s.SpecializesTo₂ a b → b ∈ L'

def MatrixSubalgebraTraceFormStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : Type) [Fintype n] [DecidableEq n]
    (E : Subalgebra ℚ (Matrix n n F)) (Ψ ε u : Matrix n n F), FiniteDimensional ℚ E →
  IsUnit Ψ.det → Ψ.transpose = -Ψ →
  (∀ a ∈ E, Ψ⁻¹ * a.transpose * Ψ ∈ E ∧ (Ψ⁻¹ * a.transpose * Ψ * a = 0 → a = 0)) →
  ε ∈ E → ε * ε = ε → (1 - ε) * u * ε = u →
  (∃ 𝒜 : Set (Matrix n n F),
    𝒜 ⊆ (Submodule.span F (E : Set (Matrix n n F)) : Set (Matrix n n F)) ∧
    (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin) = LinearMap.range (ε + u).mulVecLin) →
  u ∈ Submodule.span F (E : Set (Matrix n n F))

def K2 {r : ℕ} (ν : (Fin r → ℤ) →₀ ℤ) : Prop :=
  ∀ q : MvPolynomial (Fin r) ℤ, q.totalDegree ≤ 2 → (ν.sum fun v n => n * MvPolynomial.eval v q) = 0

def QuadraticInterpolation : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (L : Subfield Ω) (r : ℕ) (θ : (Fin r → ℤ) → Ω),
  (∀ ν : (Fin r → ℤ) →₀ ℤ, K2 ν → (∀ v ∈ ν.support, θ v ≠ 0) → (ν.prod fun v n => θ v ^ n) ∈ L) →
    ∃ Q : (Fin r → ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ v, θ v / (Q v : Ω) ∈ L

def QuadraticProductRelation : Prop :=
  ∀ (Ω : Type) [Field Ω] (r : ℕ) (Q : (Fin r → ℤ) → Ωˣ), IsQuadraticUnitsFunction Q → ∀ ν : (Fin r → ℤ) →₀ ℤ, K2 ν →
    (ν.prod fun v n => Q v ^ n) = 1

end PadicSections.G.ThetaVarieties
