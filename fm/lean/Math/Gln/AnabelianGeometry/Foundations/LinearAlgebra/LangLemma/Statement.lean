import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def SemilinearFixedOrKilled : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T : V →+ V),
    (∀ (c : k) (v : V), T (c • v) = c ^ p • T v) → Nontrivial V →
    ∃ w : V, w ≠ 0 ∧ (T w = w ∨ T w = 0)

def SemilinearLangTheorem₂ : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T : V →+ V),
    (∀ (c : k) (v : V), T (c • v) = c ^ p • T v) →
    Nat.card {v : V // T v = v} = p ^ stableRank k T ∧ Function.Surjective (fun v : V => T v - v)

end FunctionFieldLFunctionRoots
end G
end PadicSections
