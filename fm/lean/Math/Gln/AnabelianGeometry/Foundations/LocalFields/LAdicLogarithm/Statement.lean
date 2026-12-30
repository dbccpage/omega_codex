import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology BigOperators

def PadicLogLimitConverges : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l), ‖x - 1‖ < 1 →
    ∃ L : PadicAlgCl l, Tendsto (fun n : ℕ => (x ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n) atTop (𝓝 L)

def PadicLogLimitAdditive : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (x y L M : PadicAlgCl l), ‖x - 1‖ < 1 → ‖y - 1‖ < 1 →
    Tendsto (fun n : ℕ => (x ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n) atTop (𝓝 L) →
    Tendsto (fun n : ℕ => (y ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n) atTop (𝓝 M) →
    Tendsto (fun n : ℕ => ((x * y) ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n) atTop (𝓝 (L + M))

def PadicLogLimitRootOfUnity : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l) (k : ℕ), 1 ≤ k → x ^ k = 1 → ‖x - 1‖ < 1 →
    Tendsto (fun n : ℕ => (x ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n) atTop (𝓝 0)

def PadicLogLimitInjective : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l), ‖x - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2 →
    Tendsto (fun n : ℕ => (x ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n) atTop (𝓝 0) → x = 1

def indFun {G E : Type} [Group G] [Fintype G] [DecidableEq G] [Field E] (C : Subgroup G)
    [DecidablePred (· ∈ C)] (η : C →* Eˣ) (g : G) : E :=
  (Fintype.card C : E)⁻¹ *
    ∑ x : G, if h : x * g * x⁻¹ ∈ C then ((η ⟨x * g * x⁻¹, h⟩ : Eˣ) : E) else 0

def Span : Prop :=
  ∀ (G E : Type) [Group G] [Fintype G] [DecidableEq G] [Field E] [IsAlgClosed E] [CharZero E]
    (f : G → E), (∀ g h, f (h * g * h⁻¹) = f g) →
    f ∈ Submodule.span E {φ : G → E | ∃ (C : Subgroup G) (_ : IsCyclic C) (_ : DecidablePred (· ∈ C))
      (η : C →* Eˣ), φ = indFun C η}

end FunctionFieldLFunctionRoots
end G
end PadicSections
