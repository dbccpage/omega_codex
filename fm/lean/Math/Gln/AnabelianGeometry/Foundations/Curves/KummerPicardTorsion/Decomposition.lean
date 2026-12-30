import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def ConstantsClosedAndFunctionField : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    IsAlgClosed (ClosureConstantField (K := K) p) ∧ B.IsFunField (ClosureConstantField (K := K) p) L

def KummerPicardMapExists : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    IsAlgClosed (ClosureConstantField (K := K) p) → B.IsFunField (ClosureConstantField (K := K) p) L →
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

theorem kummerPicardCorrespondence_of_constantsClosed (hS : ConstantsClosedAndFunctionField) (hC : KummerPicardMapExists) : KummerPicardCorrespondence := by
  intro p hp ka K _ _ _ _ _ hK L hL hKL hT
  obtain ⟨h1, h2⟩ := hS p hp ka K hK L hL hKL hT
  exact ⟨h1, h2, hC p hp ka K hK L hL hKL hT h1 h2⟩

end G
end PadicSections

end
