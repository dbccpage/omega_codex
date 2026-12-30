import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.CanonicalGenerator
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Main
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.CoordinateInTower

noncomputable section

namespace PadicSections
namespace G
namespace LayerValuationTransfer

open B HR Polynomial

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem aeval_coe (Z : MarkedLineTower l a) (P : k[X]) :
    ((aeval Z P : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = aeval (Z : AlgebraicClosure (RatFunc k)) P := by
  exact (Polynomial.aeval_algebraMap_apply (AlgebraicClosure (RatFunc k)) Z P).symm

theorem zpow_le_self {G : Type} [LinearOrderedCommGroupWithZero G] (x : G) (h0 : 0 < x) (h1 : x < 1) (n : ℤ)
    (hn : x ^ n < 1) : x ^ n ≤ x := by
  have hs := zpow_right_strictAnti₀ h0 h1
  have hpos : 0 < n := by
    have : x ^ n < x ^ (0 : ℤ) := by rw [zpow_zero]; exact hn
    exact hs.lt_iff_gt.1 this
  have : x ^ n ≤ x ^ (1 : ℤ) := hs.antitone (by omega)
  rwa [zpow_one] at this

end LayerValuationTransfer
end G
end PadicSections

namespace PadicSections
namespace G
namespace LayerValuationTransfer

open B HR Polynomial

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem tr_le (H : Subgroup (MarkedLineGaloisGroup l a)) (hL : layerTowerEq H)
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a))
    (W' : towerPlace k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H))
    (hW' : ∀ x, x ∈ W'.1 ↔ layerTowerEquiv H hL x ∈ W.1) (x y : towerLayerField H) :
    (KummerOrderDivisibility.below W').1.valuation x ≤ (KummerOrderDivisibility.below W').1.valuation y ↔
      W.1.valuation (x : MarkedLineTower l a) ≤ W.1.valuation (y : MarkedLineTower l a) := by
  have hc : (KummerOrderDivisibility.below W').1 =
      W.1.comap ((layerTowerEquiv H hL).toRingHom.comp
        (algebraMap (towerLayerField H) (twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)))) := by
    ext u
    show algebraMap (towerLayerField H) _ u ∈ W'.1 ↔ _
    rw [hW']
    rfl
  rw [hc, PolynomialValuationAtValue.comap_le]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, layerTowerEquiv_alg]

theorem tr_one (H : Subgroup (MarkedLineGaloisGroup l a)) (hL : layerTowerEq H)
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a))
    (W' : towerPlace k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H))
    (hW' : ∀ x, x ∈ W'.1 ↔ layerTowerEquiv H hL x ∈ W.1) (x : twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)) :
    W'.1.valuation x = 1 ↔ W.1.valuation (layerTowerEquiv H hL x) = 1 := by
  have hc : W'.1 = W.1.comap (layerTowerEquiv H hL).toRingHom := by
    ext u; exact hW' u
  have h1 := PolynomialValuationAtValue.comap_le (layerTowerEquiv H hL).toRingHom W.1 x 1
  have h2 := PolynomialValuationAtValue.comap_le (layerTowerEquiv H hL).toRingHom W.1 1 x
  rw [← hc, map_one] at h1 h2
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_one] at h1 h2
  constructor
  · intro h; exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h; exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end LayerValuationTransfer
end G
end PadicSections
