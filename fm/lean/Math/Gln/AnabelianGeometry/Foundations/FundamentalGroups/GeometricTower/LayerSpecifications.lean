import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def KummerRelationLevelProperties (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z : ℕ → proL ka₂ K₂ l)
    (z' : ℕ → proL ka₁ K₁ l) : Prop :=
  IsCompatiblePrimitiveRootSystem l z ∧ IsCompatiblePrimitiveRootSystem l z' ∧
  ∀ S : Subgroup (proLGeometricGroup ka₂ K₂ l), IsOpenLevelSubgroup S → ∀ a : ℕ,
    (∀ f ∈ proLGeometricFixedField S, f ≠ 0 → ∃ f' ∈ proLGeometricFixedField (imageSubgroupUnderIso al S), GeometricKummerRelation al z z' S a f f') ∧
    (∀ f' ∈ proLGeometricFixedField (imageSubgroupUnderIso al S), f' ≠ 0 → ∃ f ∈ proLGeometricFixedField S, GeometricKummerRelation al z z' S a f f') ∧
    (∀ f₁ ∈ proLGeometricFixedField S, ∀ f₂ ∈ proLGeometricFixedField S, ∀ f₁' ∈ proLGeometricFixedField (imageSubgroupUnderIso al S),
      ∀ f₂' ∈ proLGeometricFixedField (imageSubgroupUnderIso al S),
      GeometricKummerRelation al z z' S a f₁ f₁' → GeometricKummerRelation al z z' S a f₂ f₂' →
        GeometricKummerRelation al z z' S a (f₁ * f₂) (f₁' * f₂')) ∧
    (∀ f ∈ proLGeometricFixedField S, ∀ f' ∈ proLGeometricFixedField (imageSubgroupUnderIso al S), GeometricKummerRelation al z z' S a f f' →
      ((∃ c ∈ proLGeometricFixedField S, c ^ (l ^ a) = f) ↔ (∃ c' ∈ proLGeometricFixedField (imageSubgroupUnderIso al S), c' ^ (l ^ a) = f'))) ∧
    (∀ f f', GeometricKummerRelation al z z' S (a + 1) f f' → GeometricKummerRelation al z z' S a f f') ∧
    (∀ (ga : proLGeometricGroup ka₂ K₂ l), ∀ f ∈ proLGeometricFixedField S, ∀ f', GeometricKummerRelation al z z' S a f f' →
      GeometricKummerRelation al z z' (geometricConjSubgroup ga S) a (ga f) (al ga f'))

def PlaceMatchingOrderProperties (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z : ℕ → proL ka₂ K₂ l)
    (z' : ℕ → proL ka₁ K₁ l)
    (be : ValuationSubring (proL ka₂ K₂ l) ≃ ValuationSubring (proL ka₁ K₁ l)) : Prop :=
  be ⊤ = ⊤ ∧
  (∀ (g : proLGeometricGroup ka₂ K₂ l) V, be (valuationSubringGaloisImage g V) = valuationSubringGaloisImage (al g) (be V)) ∧
  (∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsKrullOpenSubgroup H → ∀ V W,
    valuationSubringRestrict (geometricLevelField H) V = valuationSubringRestrict (geometricLevelField H) W ↔
      valuationSubringRestrict (geometricLevelField (imageSubgroupUnderIso al H)) (be V) = valuationSubringRestrict (geometricLevelField (imageSubgroupUnderIso al H)) (be W)) ∧
  (∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsKrullOpenSubgroup H →
    picZeroTorsionCard (geometricLevelField H) l = picZeroTorsionCard (geometricLevelField (imageSubgroupUnderIso al H)) l) ∧
  ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsKrullOpenSubgroup H → ∃ u : (ZMod l)ˣ,
    ∀ (f : geometricLevelField H) (f' : geometricLevelField (imageSubgroupUnderIso al H)), GeometricKummerRelation al z z' H 1 f f' →
      ∀ V, V ≠ ⊤ → ∀ m m' : ℤ, HasOrderAtValuation (valuationSubringRestrict (geometricLevelField H) V) f m →
        HasOrderAtValuation (valuationSubringRestrict (geometricLevelField (imageSubgroupUnderIso al H)) (be V)) f' m' → (m' : ZMod l) = (u : ZMod l) * m

def PreservesPrincipalDivisors (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (be : ValuationSubring (proL ka₂ K₂ l) ≃ ValuationSubring (proL ka₁ K₁ l)) : Prop :=
  ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsKrullOpenSubgroup H →
    ∀ (D : ValuationDivisor (geometricLevelField H)) (D' : ValuationDivisor (geometricLevelField (imageSubgroupUnderIso al H))),
      (∀ V, D (valuationSubringRestrict (geometricLevelField H) V) = D' (valuationSubringRestrict (geometricLevelField (imageSubgroupUnderIso al H)) (be V))) →
        (IsPrincipalValuationDivisor D ↔ IsPrincipalValuationDivisor D')

def HasCompatibleLevelFieldMaps (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (be : ValuationSubring (proL ka₂ K₂ l) ≃ ValuationSubring (proL ka₁ K₁ l)) : Prop :=
  ∃ th : ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsKrullOpenSubgroup H → H.Normal → geometricLevelField H →+* proL ka₁ K₁ l,
    (∀ (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) hH hN (x : geometricLevelField H), th H hH hN x ∈ geometricLevelField (imageSubgroupUnderIso al H)) ∧
    (∀ (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) hH hN, ∀ y ∈ geometricLevelField (imageSubgroupUnderIso al H), ∃ x : geometricLevelField H, th H hH hN x = y) ∧
    (∀ (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) hH hN V (x : geometricLevelField H), (x : proL ka₂ K₂ l) ∈ V ↔ th H hH hN x ∈ be V) ∧
    (∀ (H₁ H₂ : Subgroup (proLGeometricGroup ka₂ K₂ l)) h₁ h₂ n₁ n₂, H₁ ≤ H₂ → ∀ (x : geometricLevelField H₂) (y : geometricLevelField H₁),
      (x : proL ka₂ K₂ l) = y → ∃ c, IsProLTowerConstant c ∧ th H₁ h₁ n₁ y = c * th H₂ h₂ n₂ x) ∧
    (∀ (g : proLGeometricGroup ka₂ K₂ l) (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) hH hN (x y : geometricLevelField H), (y : proL ka₂ K₂ l) = g (x : proL ka₂ K₂ l) →
      ∃ c, IsProLTowerConstant c ∧ al g (th H hH hN x) = c * th H hH hN y)

end G
end PadicSections

end
