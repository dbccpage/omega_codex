import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField GenusZeroSpecialisation HR

def TowerPlaceHasValue {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (z : MarkedLineTower l a) (c : Option k) : Prop :=
  match c with
  | some c' => W.1.valuation (z - algebraMap k (MarkedLineTower l a) c') < 1
  | none => 1 < W.1.valuation z

def NormalisedChainInTower : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S →
    ∃ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _),
      S.Finite ∧ none ∈ S ∧ 3 ≤ S.ncard ∧
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ∈
        Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z}) ∧
      (∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a),
        ((∃ i, Over l a (a i) W) ↔ ∃ c ∈ S, TowerPlaceHasValue W ⟨z, hz⟩ c)) ∧
      ∀ σ : MarkedLineGaloisGroup l a, Chain l a ((σ ⟨z, hz⟩ : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) S

end G
end PadicSections
