import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.FixedFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

namespace PadicSections
namespace G

open Classical B ProSigmaTower

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def IsKummerCharacter {p : ℕ} [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)]
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)) (N : Subgroup (primeToPGaloisGroup k L A p)) (n : ℕ)
    (f : towerFixedField (k := k) (L := L) (A := A) N) (ch : N →* Multiplicative (ZMod n)) : Prop :=
  ∀ (σ : N) (y : primeToPTower k L A p), y ^ n = ((f : primeToPTower k L A p)) →
    (σ : primeToPGaloisGroup k L A p) y =
      algebraMap L _ (algebraMap k L (V.ze n)) ^ (Multiplicative.toAdd (ch σ)).val * y

def KummerCharacterExists : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), TowerHomologyPremises p q g k L A ps V →
    ∀ N : Subgroup (primeToPGaloisGroup k L A p), IsOpen (N : Set (primeToPGaloisGroup k L A p)) →
      (∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ f : towerFixedField (k := k) (L := L) (A := A) N, f ≠ 0 →
        ∃ y : primeToPTower k L A p, y ^ n = (f : primeToPTower k L A p)) ∧
      ∀ l : ℕ, l.Prime → l ≠ p → ∀ c : ℕ,
        (∀ f : towerFixedField (k := k) (L := L) (A := A) N, f ≠ 0 →
          ∃ ch : N →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set N) ∧
            IsKummerCharacter V N (l ^ c) f ch) ∧
        ∀ ch : N →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set N) →
          ∃ f : towerFixedField (k := k) (L := L) (A := A) N, f ≠ 0 ∧
            IsKummerCharacter V N (l ^ c) f ch

def PrincipalDivisorDegreeZero₂ : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    ∀ f : F, f ≠ 0 →
      (∀ (V : HPlace k F) (t : F), IsUnif V t →
        V.1.valuation f = V.1.valuation t ^ PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V) ∧
      (Function.support (fun V : HPlace k F => PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V)).Finite ∧
      ∑ᶠ V : HPlace k F, PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V = 0

def DivisorResiduesRealised : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    ∀ n : ℕ, 1 ≤ n → ∀ r : HPlace k F → ZMod n, (Function.support r).Finite →
      ∑ᶠ V, r V = 0 →
        ∃ f : F, f ≠ 0 ∧ ∀ V, ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V : ℤ) : ZMod n) = r V

end G
end PadicSections
