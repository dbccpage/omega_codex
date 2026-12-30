import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

open B

def frobeniusPowFixesPlace : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S),
    twTowHyp k L A l S → twFrob Q ph → ∀ x : HPlace k L, ∃ n : ℕ, 1 ≤ n ∧
      ∀ y y' : L, (ph ^ n) (algebraMap L _ y) = algebraMap L _ y' → (y ∈ x.1 ↔ y' ∈ x.1)

def frobeniusPowActsProL : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S),
    twTowHyp k L A l S → twFrob Q ph → ∃ m : ℕ, 1 ≤ m ∧ ∀ t : ℕ, 1 ≤ t →
      ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
        (∀ g g', twIsConj (ph ^ (m * t)) g g' → (g ∈ N ↔ g' ∈ N)) →
        ∃ a : ℕ, ∀ g g', twIsConj (ph ^ (m * t * l ^ a)) g g' → g' * g⁻¹ ∈ N

def frobeniusConjIsHomeomorph : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S),
    twTowHyp k L A l S → twFrob Q ph →
      ∃ c : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S, ∀ g, twIsConj ph g (c g)

end G
end PadicSections

end
