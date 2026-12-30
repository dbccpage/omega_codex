import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def AutInvariantCanonicalClass : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∃ K : HDiv k F, HDiv.deg K = 2 * g - 2 ∧
      ∀ β : ConstantPreservingAut₃ k F, (∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c) →
        HDiv.push β K - K ∈ Prin k F

def DegreeZeroDivisorTorsion : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ D : HDiv k F, HDiv.deg D = 0 → ∃ N : ℕ, 0 < N ∧ N • D ∈ Prin k F

def FiniteTorsionPlaces : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 1 ≤ g → ∀ (P0 : HPlace k F) (N : ℕ), 0 < N →
      {P : HPlace k F | N • (Finsupp.single P (1 : ℤ) - Finsupp.single P0 1) ∈ Prin k F}.Finite

end O
end PadicSections
