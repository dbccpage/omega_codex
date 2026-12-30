import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CuspStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

def IsUnramifiedTowerCharacter {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) {n : ℕ}
    (ch : H →* Multiplicative (ZMod n)) : Prop :=
  ∀ (W : towerPlace k L A l S) (g : H), (g : towerGaloisGroup₂ k L A l S) ∈ twStab W → ch g = 1

def FrobeniusEigenKilledByUnramified : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      (∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔
        ph y ∈ IntermediateField.fixedField H) →
      ∀ x : H, twIsConj ph (x : towerGaloisGroup₂ k L A l S) ((x : towerGaloisGroup₂ k L A l S) ^ Q) →
      ∀ ch : H →* Multiplicative (ZMod l), IsOpen (ch.ker : Set H) → IsUnramifiedTowerCharacter H ch → ch x = 1

def CuspidalOfKilledByUnramified : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ g : towerGaloisGroup₂ k L A l S, g ≠ 1 →
      (∀ (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hg : g ∈ H), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
        ∀ ch : H →* Multiplicative (ZMod l), IsOpen (ch.ker : Set H) → IsUnramifiedTowerCharacter H ch →
          ch ⟨g, hg⟩ = 1) →
      ∃ W : towerPlace k L A l S, twOverSet k L S _ W.1 ∧ g ∈ twStab W

def FrobeniusEigenMemInertia : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ x : towerGaloisGroup₂ k L A l S, x ≠ 1 → twIsConj ph x (x ^ Q) →
      ∃ W : towerPlace k L A l S, twOverSet k L S _ W.1 ∧ x ∈ twStab W

end G
end PadicSections

end
