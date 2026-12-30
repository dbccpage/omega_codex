import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def ClosureConstantField (p : ℕ) : Subfield (Cl K) := Subfield.closure (kSet (K := K) p)

def SubfieldInclusionAlgebra {k L : Subfield (Cl K)} (h : k ≤ L) : Algebra k L :=
  (Subfield.inclusion h).toAlgebra

def GeometricGroupOfSubfield (L : Subfield (Cl K)) : Set (GK K) := {g | ∀ x ∈ L, g x = x}

def IsUnramifiedGeometricCharacter (n : ℕ) (L : Subfield (Cl K)) (χ : GK K → Cl K) : Prop :=
  (∀ g ∈ GeometricGroupOfSubfield L, ∀ h ∈ GeometricGroupOfSubfield L, χ (g * h) = χ g * χ h) ∧
  (∀ g ∈ GeometricGroupOfSubfield L, χ g ^ n = 1) ∧
  (∃ N : Subgroup (GK K), IsOpen (N : Set (GK K)) ∧ ∀ g ∈ N, g ∈ GeometricGroupOfSubfield L → χ g = 1) ∧
  ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w → χ g = 1

def KummerPicardCorrespondence : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    IsAlgClosed (ClosureConstantField (K := K) p) ∧ B.IsFunField (ClosureConstantField (K := K) p) L ∧
    ∃ Φ : ℕ → (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) L,
      (∀ n : ℕ, 1 ≤ n → ¬ p ∣ n →
        (∀ χ, IsUnramifiedGeometricCharacter n L χ → n • Φ n χ = 0) ∧
        (∀ χ χ', IsUnramifiedGeometricCharacter n L χ → IsUnramifiedGeometricCharacter n L χ' → Φ n (fun g => χ g * χ' g) = Φ n χ + Φ n χ') ∧
        (∀ χ χ', IsUnramifiedGeometricCharacter n L χ → IsUnramifiedGeometricCharacter n L χ' →
          (Φ n χ = Φ n χ' ↔ ∀ g ∈ GeometricGroupOfSubfield L, χ g = χ' g)) ∧
        (∀ x : B.PicardZero (ClosureConstantField (K := K) p) L, n • x = 0 → ∃ χ, IsUnramifiedGeometricCharacter n L χ ∧ Φ n χ = x)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ¬ p ∣ n * m → ∀ χ, IsUnramifiedGeometricCharacter (n * m) L χ →
        Φ n (fun g => χ g ^ m) = m • Φ (n * m) χ) ∧
      ∀ s : GK K, (∀ x : Cl K, s x ∈ L ↔ x ∈ L) →
        ∃ σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L, (∀ x : L, ((σ.σ x : L) : Cl K) = s x) ∧
          ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → ∀ χ, IsUnramifiedGeometricCharacter n L χ →
            Φ n (fun g => s (χ (s⁻¹ * g * s))) = B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ (Φ n χ)

end G
end PadicSections

end
