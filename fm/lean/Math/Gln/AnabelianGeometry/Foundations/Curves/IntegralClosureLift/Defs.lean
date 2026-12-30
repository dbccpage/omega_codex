import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FunctionFieldCuspElement

open FrobeniusLevelData

abbrev ReducedCoordinateRing (X : FrobeniusLevelData) : Subalgebra X.k X.K := Algebra.adjoin X.k {X.red X.Dt.y}

def IntegralClosureFacts (X : FrobeniusLevelData) : Prop :=
  X.yD ≠ 0 ∧
  (∃ G : Finset X.K, (∀ g ∈ G, IsIntegral (ReducedCoordinateRing X) g) ∧
     ∀ o : X.K, IsIntegral (ReducedCoordinateRing X) o → o ∈ Algebra.adjoin (ReducedCoordinateRing X) (G : Set X.K)) ∧
  ∃ s : X.K, IsIntegral (ReducedCoordinateRing X) s ∧ s ≠ 0 ∧
    (∀ v : ValuationSubring X.K, v ≠ ⊤ → X.red X.Dt.y ∈ v →
      (v.valuation s < 1 ↔ X.Cusp v)) ∧
    (∃ (m : ℕ) (o : X.K), IsIntegral (ReducedCoordinateRing X) o ∧ s * o = X.yD ^ m) ∧
    (∃ (e : ℕ) (b : X.K), IsIntegral (ReducedCoordinateRing X) b ∧ s ^ e = X.red X.Dt.y * b) ∧
    ∀ i, ∃ m : ℕ, IsIntegral (ReducedCoordinateRing X) (s ^ m * X.hb i) ∧
      IsIntegral (ReducedCoordinateRing X) (s ^ m * (X.hb i)⁻¹)

def AllIntegralClosureFacts : Prop := ∀ X : FrobeniusLevelData, X.IsFrobeniusLevelData → IntegralClosureFacts X

end FunctionFieldCuspElement
end Hzk
end G
end PadicSections
