import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedCharsFinite₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → ∀ c : ℕ,
      {ch : H →* Multiplicative (ZMod (l ^ c)) | IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch}.Finite

def UnramifiedEigencharBound : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      (∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔
        ph y ∈ IntermediateField.fixedField H) →
      ∃ e : ℕ, ∀ c : ℕ,
        Nat.card {ch : H →* Multiplicative (ZMod (l ^ c)) // IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch ∧
          ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) → ch g' = ch g ^ Q} ∣
          l ^ e

def FrobeniusConjHomeomorph : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
      ∃ c : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S, ∀ g, twIsConj ph g (c g)

def UnramifiedCharLifting₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → ∀ c : ℕ,
    ∀ ch : H →* Multiplicative (ZMod l), IsOpen (ch.ker : Set H) → IsUnramifiedTowerCharacter H ch →
      ∃ ch' : H →* Multiplicative (ZMod (l ^ (c + 1))), IsOpen (ch'.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch' ∧
        ∀ g : H, Multiplicative.toAdd (ch g) =
          ZMod.castHom (dvd_pow_self l (Nat.succ_ne_zero c)) (ZMod l) (Multiplicative.toAdd (ch' g))

def EigenelementCharAnnihilated : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      (∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔
        ph y ∈ IntermediateField.fixedField H) →
      ∃ e : ℕ, ∀ x : H, twIsConj ph (x : towerGaloisGroup₂ k L A l S) ((x : towerGaloisGroup₂ k L A l S) ^ Q) →
        ∀ ch : H →* Multiplicative (ZMod (l ^ (e + 1))), IsOpen (ch.ker : Set H) → IsUnramifiedTowerCharacter H ch →
          ch x ^ (l ^ e) = 1

end G
end PadicSections

end
