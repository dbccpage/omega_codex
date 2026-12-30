import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def FrobeniusDescentToFiniteField : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∃ (s : ℕ) (pi : ConstantPreservingAut₃ k F), 0 < s ∧
      (∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))) ∧
      IntermediateField.adjoin k {x : F | pi.σ x = x} = ⊤

def FunctionFieldHasPlace₂ : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → Nonempty (HPlace k F)

def PlaceFixedByFrobeniusPow : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ (s : ℕ) (pi : ConstantPreservingAut₃ k F), 0 < s →
      (∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))) →
      IntermediateField.adjoin k {x : F | pi.σ x = x} = ⊤ →
    ∀ V : HPlace k F, ∃ n : ℕ, 0 < n ∧ HPlace.push (ConstantPreservingAutPowers.pow pi n) V = V

def LinearAutFiniteOfGenusGeTwo : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g →
      {β : ConstantPreservingAut₃ k F | ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c}.Finite

end O
end PadicSections
