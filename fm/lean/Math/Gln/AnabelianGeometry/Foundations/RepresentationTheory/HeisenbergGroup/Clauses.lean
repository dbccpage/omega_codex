import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.HeisenbergRepresentation
open PadicSections.G.ThetaVarieties

structure Hy {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
    (e : G → G → kˣ) (T : G → V ≃ₗ[k] V) : Prop where
  card : (Nat.card G : k) ≠ 0
  nd : ∀ a, (∀ b, e a b = 1) → a = 0
  cm : ∀ a b v, T a (T b v) = (e a b : k) • T b (T a v)
  ml : ∀ a b, ∃ c : kˣ, ∀ v, T (a + b) v = (c : k) • T a (T b v)
  dim : Module.finrank k V ^ 2 = Nat.card G

def P1 : Prop := ∀ (k G V : Type) [Field k] [IsAlgClosed k] [AddCommGroup G] [Finite G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (e : G → G → kˣ) (T : G → V ≃ₗ[k] V), Hy e T →
    ∀ W : AddSubgroup G, (∀ a ∈ W, ∀ b ∈ W, e a b = 1) → (⨆ α, JointEigenspace₅ T W α) = ⊤

def P2 : Prop := ∀ (k G V : Type) [Field k] [IsAlgClosed k] [AddCommGroup G] [Finite G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (e : G → G → kˣ) (T : G → V ≃ₗ[k] V), Hy e T →
    ∀ W : AddSubgroup G, (∀ a ∈ W, ∀ b ∈ W, e a b = 1) → ∀ α, JointEigenspace₅ T W α ≠ ⊥ →
    Module.finrank k (JointEigenspace₅ T W α) * Nat.card W = Module.finrank k V

def P3 : Prop := ∀ (k G V : Type) [Field k] [IsAlgClosed k] [AddCommGroup G] [Finite G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (e : G → G → kˣ) (T : G → V ≃ₗ[k] V), Hy e T →
    ∀ W : AddSubgroup G, (∀ a ∈ W, ∀ b ∈ W, e a b = 1) → ∀ α, JointEigenspace₅ T W α ≠ ⊥ →
    ∀ b, (JointEigenspace₅ T W α).map (T b : V →ₗ[k] V) = JointEigenspace₅ T W fun a => (e a b : k) * α a

def P4 : Prop := ∀ (k G V : Type) [Field k] [IsAlgClosed k] [AddCommGroup G] [Finite G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (e : G → G → kˣ) (T : G → V ≃ₗ[k] V), Hy e T →
    ∀ W : AddSubgroup G, (∀ a ∈ W, ∀ b ∈ W, e a b = 1) → ∀ α, JointEigenspace₅ T W α ≠ ⊥ →
    ∀ α', JointEigenspace₅ T W α' ≠ ⊥ → ∃ b, (JointEigenspace₅ T W α).map (T b : V →ₗ[k] V) = JointEigenspace₅ T W α'

def P5 : Prop := ∀ (k G V : Type) [Field k] [IsAlgClosed k] [AddCommGroup G] [Finite G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (e : G → G → kˣ) (T : G → V ≃ₗ[k] V), Hy e T →
    ∀ W : AddSubgroup G, (∀ a ∈ W, ∀ b ∈ W, e a b = 1) → ∀ α, JointEigenspace₅ T W α ≠ ⊥ →
    ∀ U ≤ JointEigenspace₅ T W α, (∀ b, (∀ a ∈ W, e a b = 1) → U.map (T b : V →ₗ[k] V) ≤ U) →
      U = ⊥ ∨ U = JointEigenspace₅ T W α

theorem heisenbergEigenspace_of_clauses (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4) (h5 : P5) : HeisenbergEigenspaceStatement := by
  intro k G V _ _ _ _ _ _ _ e T hc hn hcm hml hd W hW
  have hy : Hy e T := ⟨hc, hn, hcm, hml, hd⟩
  exact ⟨h1 k G V e T hy W hW, fun α hα =>
    ⟨h2 k G V e T hy W hW α hα, h3 k G V e T hy W hW α hα, h4 k G V e T hy W hW α hα,
      h5 k G V e T hy W hW α hα⟩⟩

end PadicSections.G.HeisenbergRepresentation
