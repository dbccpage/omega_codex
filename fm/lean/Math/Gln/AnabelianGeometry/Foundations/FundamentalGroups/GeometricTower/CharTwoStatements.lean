import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.Constants

namespace PadicSections
namespace G

def GeometricAnabelianHypotheses (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) : Prop :=
  p.Prime ∧ l.Prime ∧ l ≠ p ∧ CharP ka₁ p ∧ CharP ka₂ p ∧
    B.IsFunField ka₁ K₁ ∧ B.IsFunField ka₂ K₂ ∧ proLPreservesInertia al ∧ proLPreservesGenusTorsion p al

def KummerCorrespondenceExists : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l),
    GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → ∃ z z', KummerRelationLevelProperties al z z'

def PlaceMatchingExists : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (z z'), GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → KummerRelationLevelProperties al z z' → ∃ be, PlaceMatchingOrderProperties al z z' be

def CanonicalDivisorKummerCharTwo : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z z' be), GeometricAnabelianHypotheses 2 l ka₁ ka₂ K₁ K₂ al →
    KummerRelationLevelProperties al z z' → PlaceMatchingOrderProperties al z z' be → CanonicalDivisorKummerProperty al z z'

def PrincipalDivisorsPreservedCharTwo : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z z' be), GeometricAnabelianHypotheses 2 l ka₁ ka₂ K₁ K₂ al →
    KummerRelationLevelProperties al z z' → PlaceMatchingOrderProperties al z z' be → CanonicalDivisorKummerProperty al z z' → PreservesPrincipalDivisors al be

def LevelFieldMapsExistOddPrime : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (z z' be), GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → l ≠ 2 → KummerRelationLevelProperties al z z' → PlaceMatchingOrderProperties al z z' be →
    PreservesPrincipalDivisors al be → HasCompatibleLevelFieldMaps al be

def FieldIsoOfLevelFieldMaps : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (z z' be), GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → PlaceMatchingOrderProperties al z z' be → HasCompatibleLevelFieldMaps al be →
    ∃ th : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
      ∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al g (th x) = th (g x)

def GeometricAnabelianCharTwo : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 →
  ∀ (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    ∀ al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, proLPreservesInertia al → proLPreservesGenusTorsion 2 al →
    ∃ th : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
      ∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al g (th x) = th (g x)

end G

theorem geometric_anabelian_char_two_of_parts (hK : G.KummerCorrespondenceExists) (hA : G.PlaceMatchingExists) (hB : G.CanonicalDivisorKummerCharTwo) (hL : G.PrincipalDivisorsPreservedCharTwo)
    (hG : G.LevelFieldMapsExistOddPrime) (hE : G.FieldIsoOfLevelFieldMaps) : G.GeometricAnabelianCharTwo := by
  intro l hl h2 ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ hF₁ hF₂ al hi hr
  have hH : G.GeometricAnabelianHypotheses 2 l ka₁ ka₂ K₁ K₂ al :=
    ⟨Nat.prime_two, hl, h2, inferInstance, inferInstance, hF₁, hF₂, hi, hr⟩
  obtain ⟨z, z', hk⟩ := hK 2 l ka₁ ka₂ K₁ K₂ al hH
  obtain ⟨be, ha⟩ := hA 2 l ka₁ ka₂ K₁ K₂ al z z' hH hk
  have hb := hB l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha
  have hll := hL l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha hb
  have hg := hG 2 l ka₁ ka₂ K₁ K₂ al z z' be hH h2 hk ha hll
  exact hE 2 l ka₁ ka₂ K₁ K₂ al z z' be hH ha hg

end PadicSections
