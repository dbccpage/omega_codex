import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

def PlaceRestrictionMatched : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∀ W W₂ : fullTowerPlace k L A l,
      (W.1.comap (fixedLayer H).val.toRingHom = W₂.1.comap (fixedLayer H).val.toRingHom ↔
        (be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom =
          (be W₂).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom)

def OrderRelationUnitAt {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) (H : Subgroup (fullTowerGaloisGroup k L A l)) (W : fullTowerPlace k L A l)
    (u : (ZMod l)ˣ) : Prop :=
  ∀ (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)), TowerKummerRelation al z z' H 1 f f' →
    ∀ (V : layerPlace H) (V' : layerPlace (partnerSubgroup₂ al H)) (t : fixedLayer H) (t' : fixedLayer (partnerSubgroup₂ al H)) (m m' : ℤ),
      liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) V' → IsUnif V t → IsUnif V' t' →
      V.1.valuation f = V.1.valuation t ^ m → V'.1.valuation f' = V'.1.valuation t' ^ m' →
      (m' : ZMod l) = (u : ZMod l) * m

def LocalUnitExists : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∀ W : fullTowerPlace k L A l,
      ∃ u : (ZMod l)ˣ, OrderRelationUnitAt al z z' be H W u

def LocalUnitsAgree : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      ∀ u : fullTowerPlace k L A l → (ZMod l)ˣ, (∀ W, OrderRelationUnitAt al z z' be H W (u W)) →
        ∀ W W₂ : fullTowerPlace k L A l, u W = u W₂

theorem towerOrderUnitExists_of (hF : PlaceRestrictionMatched) (hL : LocalUnitExists) (hC : LocalUnitsAgree) : TowerOrderUnitExists := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hP hK hB
  refine ⟨fun H hH W W₂ => hF p l k L A k' L' A' al z z' be hP hK hB H hH W W₂, ?_, ?_⟩
  · intro H hH
    exact (hP.2.2.2.2.2.2 H hH).2.2
  · intro H hH
    classical
    let u : fullTowerPlace k L A l → (ZMod l)ˣ := fun W =>
      Classical.choose (hL p l k L A k' L' A' al z z' be hP hK hB H hH W)
    have hu : ∀ W, OrderRelationUnitAt al z z' be H W (u W) := fun W =>
      Classical.choose_spec (hL p l k L A k' L' A' al z z' be hP hK hB H hH W)
    have hc := hC p l k L A k' L' A' al z z' be hP hK hB H hH u hu
    refine ⟨if h : Nonempty (fullTowerPlace k L A l) then u (Classical.choice h) else 1, ?_⟩
    intro f f' hR W V V' t t' m m' hV hV' ht ht' hm hm'
    have hne : Nonempty (fullTowerPlace k L A l) := ⟨W⟩
    rw [dif_pos hne, hc (Classical.choice hne) W]
    exact hu W f f' hR V V' t t' m m' hV hV' ht ht' hm hm'

end G
end PadicSections

end
