import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

def constantExtensionInClosure {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (p n : ℕ) :
    IntermediateField K' (Cl K') :=
  K2 ⊔ IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x}

theorem le_constantExtension {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (p n : ℕ) :
    K2 ≤ constantExtensionInClosure K2 p n := le_sup_left

def constantsEmbedding₂ {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] : k →+* Cl K' :=
  (K2.val : K2 →ₐ[K'] Cl K').toRingHom.comp (algebraMap k K2)

def PowOfSeparatingElement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k M : Type) [Field k] [Field M] [Algebra k M], Finite k → CharP k p →
    B.IsFunField k M → ∀ h : M, h ∉ Set.range (algebraMap k M) →
    ∃ (b : ℕ) (y : M), y ^ (p ^ b) = h ∧ Transcendental k y ∧
      Algebra.IsSeparable (IntermediateField.adjoin k {y}) M

def ResidueAlgebraicOverConstants : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [Algebra k M], Finite k → B.IsFunField k M →
    ∀ v : ValuationSubring M, v ≠ ⊤ → ∀ x ∈ v,
    ∃ g : Polynomial k, g ≠ 0 ∧ v.valuation (Polynomial.aeval x g) < 1

def FiniteZerosAndPoles : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [Algebra k M], Finite k → B.IsFunField k M →
    ∀ x : M, x ≠ 0 → {v : ValuationSubring M | v ≠ ⊤ ∧ v.valuation x ≠ 1}.Finite

def ConstantExtensionConstants : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2], Finite k → CharP k p → B.IsFunField k K2 → FiniteDimensional K' K2 →
    ∀ (r n : ℕ), Nat.card k = p ^ r → r ∣ n → 1 ≤ n →
    ∀ x : Cl K', x ∈ constantExtensionInClosure K2 p n → (∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) → x ^ (p ^ n) = x

def ModelConstantExtension : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2], Finite k → CharP k p → B.IsFunField k K2 → FiniteDimensional K' K2 →
    ∀ y : K2, Transcendental k y → Algebra.IsSeparable (IntermediateField.adjoin k {y}) K2 →
    ∃ N : Polynomial k, N ≠ 0 ∧ ∃ th : K2, ∀ (r n : ℕ), Nat.card k = p ^ r → r ∣ n → 1 ≤ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3, (0 : k3) ∉ Fs →
    (∀ a : Cl K', a ≠ 0 → Polynomial.eval₂ (constantsEmbedding₂ K2 k) a N = 0 →
      ∃ b ∈ Fs, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a) →
    IsMonogenicModelData k3 (IntermediateField.inclusion (le_constantExtension K2 p n) y) Fs
      (IntermediateField.inclusion (le_constantExtension K2 p n) th)

def ExistsGaloisClosureRationalPlaces : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2], Finite k → CharP k p → B.IsFunField k K2 → FiniteDimensional K' K2 →
    ∀ y : K2, Transcendental k y → Algebra.IsSeparable (IntermediateField.adjoin k {y}) K2 →
    ∃ N : Polynomial k, N ≠ 0 ∧ ∀ P : Polynomial k, P ≠ 0 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ∣ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3, (0 : k3) ∉ Fs →
    (∀ b ∈ Fs, Polynomial.eval₂ (constantsEmbedding₂ K2 k)
      ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') (P * N) = 0) →
    (∀ a : Cl K', a ≠ 0 → Polynomial.eval₂ (constantsEmbedding₂ K2 k) a N = 0 →
      ∃ b ∈ Fs, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a) →
    ∃ Kt : IntermediateField (constantExtensionInClosure K2 p n) (AlgebraicClosure (constantExtensionInClosure K2 p n)),
      FiniteDimensional (constantExtensionInClosure K2 p n) Kt ∧
      IsGalois (IntermediateField.adjoin k3
        {(algebraMap (constantExtensionInClosure K2 p n) Kt (IntermediateField.inclusion (le_constantExtension K2 p n) y))})
        Kt ∧
      B.IsFunField k3 Kt ∧
      (∃ tht : Kt, IsMonogenicModelData k3 (algebraMap (constantExtensionInClosure K2 p n) Kt
        (IntermediateField.inclusion (le_constantExtension K2 p n) y)) Fs tht) ∧
      ∀ v ∈ NonUnitPlacesOfTranslates k3 (algebraMap (constantExtensionInClosure K2 p n) Kt
        (IntermediateField.inclusion (le_constantExtension K2 p n) y)) Fs,
        Nat.card (IsLocalRing.ResidueField v) = Nat.card k3

end KummerReductionSourceData
end G
end PadicSections
