import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PrimePowerStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.KummerCharacters

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR Polynomial

def OrderDivisibleOfInertiaFixes : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _),
    ∀ b N : ℕ, 1 ≤ b → N = l ^ b → ∀ y : MarkedLineTower l a, y ≠ 0 →
    (∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) (y ^ N) = y ^ N) → ∀ P Q : k[X], P ≠ 0 → Q ≠ 0 →
    (y : AlgebraicClosure (RatFunc k)) ^ N * aeval z Q = aeval z P →
    ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a),
      (∀ s ∈ twStab W ⊓ fx l a z, s y = y) →
      (∀ c : k, TowerPlaceHasValue W ⟨z, hz⟩ (some c) →
        (N : ℤ) ∣ (P.rootMultiplicity c : ℤ) - (Q.rootMultiplicity c : ℤ)) ∧
      (TowerPlaceHasValue W ⟨z, hz⟩ none → (N : ℤ) ∣ (P.natDegree : ℤ) - (Q.natDegree : ℤ))

end G
end PadicSections
