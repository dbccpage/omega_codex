import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR

def ChainFixerCharacterIsKummer : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ ze : k, IsPrimitiveRoot ze l →
    ∀ ch : fx l a z →* Multiplicative (ZMod l), IsOpen (ch.ker : Set (fx l a z)) →
    ∃ (y : MarkedLineTower l a) (s : Finset k) (m : k → ℕ), (∀ c ∈ s, some c ∈ S) ∧ (∀ c, m c < l) ∧
      (y : AlgebraicClosure (RatFunc k)) ^ l =
        ∏ c ∈ s, (z - algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) c)) ^ (m c) ∧
      ∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) y = cM l a ze ^ (Multiplicative.toAdd (ch σ)).val * y

end G
end PadicSections
