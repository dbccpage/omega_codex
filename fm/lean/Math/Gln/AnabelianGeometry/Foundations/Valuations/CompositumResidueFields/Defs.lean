import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.DegreeZero
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.FrobeniusOrbit

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

abbrev baseElementInCompositum {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (p n : ℕ) : galoisConstantCompositum K2 k y p n :=
  algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
    (IntermediateField.inclusion (le_constantExtension K2 p n) y)

def galoisClosureInCompositum {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (p n : ℕ) : Subfield (galoisConstantCompositum K2 k y p n) :=
  (galoisClosureOverAdjoin K2 k y).toSubfield.comap (galoisConstantCompositum K2 k y p n).val.toRingHom

def constantsToCompositum {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (p n : ℕ) : k →+* galoisConstantCompositum K2 k y p n :=
  (algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)).comp
    ((IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom.comp (algebraMap k K2))

abbrev compositumAlgebra {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (p n : ℕ) : Algebra k (galoisConstantCompositum K2 k y p n) :=
  (constantsToCompositum K2 k y p n).toAlgebra

def ResiduePowFixedOfGenerated : Prop :=
  ∀ (M : Type) [Field M] (p : ℕ), p.Prime → ∀ [CharP M p] (L : Subfield M) (v : ValuationSubring M)
    (e N : ℕ), 1 ≤ e → 1 ≤ N →
    (∀ x : M, x ∈ Subfield.closure ((L : Set M) ∪ {c | c ^ (p ^ (e * N)) = c})) →
    Nat.card {c : M // c ^ (p ^ (e * N)) = c} = p ^ (e * N) →
    (∀ x ∈ L, x ∈ v → v.valuation (x ^ (p ^ e) - x) < 1) →
    ∀ u ∈ v, v.valuation (u ^ (p ^ (e * N)) - u) < 1

def ResidueFieldCardOfPowFixed : Prop :=
  ∀ (M k3 : Type) [Field M] [Field k3] [Algebra k3 M] [Finite k3] (v : ValuationSubring M),
    (∀ c : k3, algebraMap k3 M c ∈ v) →
    (∀ u ∈ v, v.valuation (u ^ Nat.card k3 - u) < 1) →
    Nat.card (IsLocalRing.ResidueField v) = Nat.card k3

def AdjoinResiduesAtRoots : Prop :=
  ∀ (M k : Type) [Field M] [Field k] [Finite k] [Algebra k M] (p : ℕ), p.Prime → ∀ [CharP M p]
    (v : ValuationSubring M) (dk : ℕ), 1 ≤ dk → (∀ c : k, c ^ (p ^ dk) = c) →
    ∀ Q : Polynomial k, Q ≠ 0 → ∀ y : M,
    (v.valuation y ≠ 1 ∨ ∃ a : M, aeval a Q = 0 ∧ v.valuation (y - a) ≠ 1) →
    ∀ z ∈ IntermediateField.adjoin k {y}, z ∈ v →
      v.valuation (z ^ (p ^ (dk * Q.natDegree.factorial)) - z) < 1

def GaloisClosureBoundedDegree : Prop :=
  ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y → ∃ D : ℕ, ∀ n : ℕ,
    letI := compositumAlgebra K2 k y p n
    ∀ x ∈ galoisClosureInCompositum K2 k y p n, ∃ f : Polynomial (galoisConstantCompositum K2 k y p n), f ≠ 0 ∧
      f.natDegree ≤ D ∧
      (∀ i, f.coeff i ∈ IntermediateField.adjoin k {baseElementInCompositum K2 k y p n}) ∧
      f.eval x = 0

def PlaceOverZeroPoleOrRoot : Prop :=
  ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y →
    ∀ Q : Polynomial k, Q ≠ 0 → ∀ n : ℕ,
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3,
    (∀ b ∈ Fs, Polynomial.eval₂ (constantsEmbedding₂ K2 k)
      ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') Q = 0) →
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    letI := compositumAlgebra K2 k y p n
    ∀ v ∈ NonUnitPlacesOfTranslates k3 (baseElementInCompositum K2 k y p n) Fs,
      v.valuation (baseElementInCompositum K2 k y p n) ≠ 1 ∨
      ∃ a : galoisConstantCompositum K2 k y p n, aeval a Q = 0 ∧
        v.valuation (baseElementInCompositum K2 k y p n - a) ≠ 1

def CompositumGeneratedByRoots : Prop :=
  ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y →
    ∀ e n : ℕ, 1 ≤ e → 1 ≤ n → e ∣ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) →
    ∃ N : ℕ, 1 ≤ N ∧ Nat.card k3 = p ^ (e * N) ∧
      (∀ x : galoisConstantCompositum K2 k y p n, x ∈ Subfield.closure
        ((galoisClosureInCompositum K2 k y p n : Set (galoisConstantCompositum K2 k y p n)) ∪
          {c | c ^ (p ^ (e * N)) = c})) ∧
      Nat.card {c : galoisConstantCompositum K2 k y p n // c ^ (p ^ (e * N)) = c} = p ^ (e * N)

end KummerReductionSourceData
end G
end PadicSections
