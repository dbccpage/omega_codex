import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.LayerDefs

noncomputable section

namespace PadicSections
namespace G

def TowerKummerRelationExists : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), towerPairHypotheses p l k L A k' L' A' al → ∃ z z', TowerKummerRelationProps al z z'

def TowerOrderUnitExists : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be

def LayerPrincipalMatchCharTwo : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), p = 2 → towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be

def LayerPrincipalMatchOddChar : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), p ≠ 2 → towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be

def LayerFieldMapsExist : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be → TowerLayerFieldMaps al be

def TowerIsomorphismExists : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ z z' (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → TowerLayerFieldMaps al be →
    ∃ th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l, isEquivariantTowerIso al th

theorem towerIsoOfMatchedPlaces_of (hK : TowerKummerRelationExists) (hA : TowerOrderUnitExists) (hL2 : LayerPrincipalMatchCharTwo) (hLP : LayerPrincipalMatchOddChar)
    (hG : LayerFieldMapsExist) (hE : TowerIsomorphismExists) : TowerIsoOfMatchedPlaces := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al h be hb
  obtain ⟨z, z', hk⟩ := hK p l k L A k' L' A' al h
  have ha := hA p l k L A k' L' A' al z z' be h hk hb
  have hl : KeepsPrincipalDivisorsOnLayers al be := by
    by_cases hp : p = 2
    · exact hL2 p l k L A k' L' A' al z z' be hp h hk hb ha
    · exact hLP p l k L A k' L' A' al z z' be hp h hk hb ha
  exact hE p l k L A k' L' A' al z z' be h hb ha (hG p l k L A k' L' A' al z z' be h hk hb ha hl)

theorem geometricTowerReconstruction_of_layerMaps (hGA : PlacesMatchedByInertia) (hK : TowerKummerRelationExists) (hA : TowerOrderUnitExists) (hL2 : LayerPrincipalMatchCharTwo)
    (hLP : LayerPrincipalMatchOddChar) (hG : LayerFieldMapsExist) (hE : TowerIsomorphismExists) : GeometricTowerReconstruction :=
  geometricTowerReconstruction_of_halves hGA (towerIsoOfMatchedPlaces_of hK hA hL2 hLP hG hE)

end G
end PadicSections

end
