import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

def adjoinToClosure {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) : IntermediateField.adjoin k {y} →+* Cl K' :=
  K2.val.toRingHom.comp (algebraMap (IntermediateField.adjoin k {y}) K2)

def minpolyRootsSet {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) : Set (Cl K') :=
  {z | ∃ x : K2, ((minpoly (IntermediateField.adjoin k {y}) x).map
    (adjoinToClosure K2 k y)).IsRoot z}

def galoisClosureOverAdjoin {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) : IntermediateField K' (Cl K') :=
  IntermediateField.adjoin K' (minpolyRootsSet K2 k y)

def galoisConstantCompositum {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (p n : ℕ) :
    IntermediateField (constantExtensionInClosure K2 p n) (Cl K') :=
  IntermediateField.extendScalars
    (le_sup_left : constantExtensionInClosure K2 p n ≤ constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y)

def separatingFunFieldHyp (p : ℕ) {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) : Prop :=
  p.Prime ∧ Finite k ∧ CharP k p ∧ B.IsFunField k K2 ∧ FiniteDimensional K' K2 ∧
    Transcendental k y ∧ Algebra.IsSeparable (IntermediateField.adjoin k {y}) K2

def CompositumFiniteGalois : Prop :=
  ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y →
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n : ℕ, n₁ ∣ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) →
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    FiniteDimensional (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n) ∧
    IsGalois (IntermediateField.adjoin k3
      {(algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
        (IntermediateField.inclusion (le_constantExtension K2 p n) y))}) (galoisConstantCompositum K2 k y p n)

def CompositumConstants : Prop :=
  ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y →
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n : ℕ, n₁ ∣ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) →
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    B.IsFunField k3 (galoisConstantCompositum K2 k y p n)

def CompositumModel : Prop :=
  ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y →
    ∃ N : Polynomial k, N ≠ 0 ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n : ℕ, n₁ ∣ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3, (0 : k3) ∉ Fs →
    (∀ a : Cl K', a ≠ 0 → Polynomial.eval₂ (constantsEmbedding₂ K2 k) a N = 0 →
      ∃ b ∈ Fs, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a) →
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    ∃ tht : galoisConstantCompositum K2 k y p n, IsMonogenicModelData k3
      (algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
        (IntermediateField.inclusion (le_constantExtension K2 p n) y)) Fs tht

def CompositumRationalPlaces : Prop :=
  ∀ (p : ℕ) (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (y : K2), separatingFunFieldHyp p K2 k y →
    ∀ Q : Polynomial k, Q ≠ 0 → ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n : ℕ, n₁ ∣ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3,
    (∀ b ∈ Fs, Polynomial.eval₂ (constantsEmbedding₂ K2 k)
      ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') Q = 0) →
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    ∀ v ∈ NonUnitPlacesOfTranslates k3 (algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
        (IntermediateField.inclusion (le_constantExtension K2 p n) y)) Fs,
      Nat.card (IsLocalRing.ResidueField v) = Nat.card k3

theorem galoisExtInsideClosure_of_compositum (hG : CompositumFiniteGalois) (hF : CompositumConstants)
    (hM : CompositumModel) (hR : CompositumRationalPlaces) : GaloisExtInsideClosure := by
  intro p hp K' _ K2 k _ _ hk hch hfun hfd y hy hsep
  have hb : separatingFunFieldHyp p K2 k y := ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩
  obtain ⟨n1, hn1, hG'⟩ := hG p K' K2 k y hb
  obtain ⟨n2, hn2, hF'⟩ := hF p K' K2 k y hb
  obtain ⟨N, hN, n3, hn3, hM'⟩ := hM p K' K2 k y hb
  refine ⟨N, hN, fun P hP => ?_⟩
  obtain ⟨n4, hn4, hR'⟩ := hR p K' K2 k y hb (P * N) (mul_ne_zero hP hN)
  refine ⟨n1 * n2 * n3 * n4,
    by simpa using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hn1 hn2) hn3) hn4, fun n hn k3 _ _ hk3 hF3 Fs h0 h1 h2 => ?_⟩
  have d1 : n1 ∣ n := Dvd.dvd.trans ⟨n2 * n3 * n4, by ring⟩ hn
  have d2 : n2 ∣ n := Dvd.dvd.trans ⟨n1 * n3 * n4, by ring⟩ hn
  have d3 : n3 ∣ n := Dvd.dvd.trans ⟨n1 * n2 * n4, by ring⟩ hn
  have d4 : n4 ∣ n := Dvd.dvd.trans ⟨n1 * n2 * n3, by ring⟩ hn
  obtain ⟨g1, g2⟩ := hG' n d1 k3 hk3 hF3
  exact ⟨galoisConstantCompositum K2 k y p n, g1, g2, hF' n d2 k3 hk3 hF3,
    hM' n d3 k3 hk3 hF3 Fs h0 h2, hR' n d4 k3 hk3 hF3 Fs h1⟩

end KummerReductionSourceData
end G
end PadicSections
