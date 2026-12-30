import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.TowerFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.CharTwoStatements
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtension

noncomputable section

namespace PadicSections
namespace G

open B

def PrincipalDivisorsPreservedOddChar : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → KummerRelationLevelProperties al z z' → PlaceMatchingOrderProperties al z z' be → PreservesPrincipalDivisors al be

def LevelFieldMapsExist : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l)
    (z z' be), GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → KummerRelationLevelProperties al z z' → PlaceMatchingOrderProperties al z z' be →
    PreservesPrincipalDivisors al be → HasCompatibleLevelFieldMaps al be

def LevelFieldReconstructionInput : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al → KummerRelationLevelProperties al z z' → PlaceMatchingOrderProperties al z z' be →
    ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsKrullOpenSubgroup H →
      ∀ β : HPlace (towerConstantSubfield (geometricLevelField H)) (geometricLevelField H) ≃
          HPlace (towerConstantSubfield (geometricLevelField (imageSubgroupUnderIso al H))) (geometricLevelField (imageSubgroupUnderIso al H)),
        (∀ (V : ValuationSubring (proL ka₂ K₂ l)) (P : HPlace (towerConstantSubfield (geometricLevelField H)) (geometricLevelField H)),
          P.1 = valuationSubringRestrict (geometricLevelField H) V → (β P).1 = valuationSubringRestrict (geometricLevelField (imageSubgroupUnderIso al H)) (be V)) →
        PartnerKummerCovers l _ _ _ _ β ∧ PartnerKummerCovers l _ _ _ _ β.symm

def GeometricAnabelianOddChar : Prop :=
  ∀ (p l : ℕ), p.Prime → p ≠ 2 → l.Prime → l ≠ p →
  ∀ (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂] [Finite ka₂]
    [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    ∀ al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, proLPreservesInertia al → proLPreservesGenusTorsion p al →
      ∃ th : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
        ∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al g (th x) = th (g x)

end G

theorem geometric_anabelian_odd_char_of_parts (hK : G.KummerCorrespondenceExists) (hA : G.PlaceMatchingExists) (hL : G.PrincipalDivisorsPreservedOddChar) (hG : G.LevelFieldMapsExist)
    (hE : G.FieldIsoOfLevelFieldMaps) : G.GeometricAnabelianOddChar := by
  intro p l hp hp2 hl hlp ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ hF₁ hF₂ al hi hr
  have hH : G.GeometricAnabelianHypotheses p l ka₁ ka₂ K₁ K₂ al :=
    ⟨hp, hl, hlp, inferInstance, inferInstance, hF₁, hF₂, hi, hr⟩
  obtain ⟨z, z', hk⟩ := hK p l ka₁ ka₂ K₁ K₂ al hH
  obtain ⟨be, ha⟩ := hA p l ka₁ ka₂ K₁ K₂ al z z' hH hk
  have hll := hL p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hH hk ha
  have hg := hG p l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha hll
  exact hE p l ka₁ ka₂ K₁ K₂ al z z' be hH ha hg

theorem geometric_anabelian_of_parts (hK : G.KummerCorrespondenceExists) (hA : G.PlaceMatchingExists) (hB : G.CanonicalDivisorKummerCharTwo) (hL : G.PrincipalDivisorsPreservedCharTwo)
    (hLP : G.PrincipalDivisorsPreservedOddChar) (hG : G.LevelFieldMapsExistOddPrime) (hGP : G.LevelFieldMapsExist) (hE : G.FieldIsoOfLevelFieldMaps) :
    G.geometricProLReconstruction := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ hp hl hlp hc₁ hc₂ hF₁ hF₂ al hi hr
  by_cases hp2 : p = 2
  · subst hp2
    have := hc₁
    have := hc₂
    exact geometric_anabelian_char_two_of_parts hK hA hB hL hG hE l hl hlp ka₁ ka₂ K₁ K₂ hF₁ hF₂ al hi hr
  · have := hc₁
    have := hc₂
    exact geometric_anabelian_odd_char_of_parts hK hA hLP hGP hE p l hp hp2 hl hlp ka₁ ka₂ K₁ K₂ hF₁ hF₂ al hi hr

end PadicSections

end
