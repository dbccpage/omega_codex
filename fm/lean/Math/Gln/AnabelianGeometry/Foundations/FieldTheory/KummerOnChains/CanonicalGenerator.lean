import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PolynomialValuation
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.OrderDivisibilityStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Surjectivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G
namespace LayerCanonicalGenerator

open B HR

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem canon [IsAlgClosed k] (hl : l.Prime) (hl0 : (l : k) ≠ 0)
    (H : Subgroup (MarkedLineGaloisGroup l a)) (hH : IsOpen (H : Set (MarkedLineGaloisGroup l a)))
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (y : MarkedLineTower l a)
    (hfix : ∀ s ∈ twStab W ⊓ H, s y = y) (zr : ℕ → k) (hzr : twRoots k l zr) :
    ∃ (hL : layerTowerEq H) (W' : towerPlace k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H))
      (si : towerGaloisGroup₂ k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)),
      twCan zr W' si ∧ si ((layerTowerEquiv H hL).symm y) = (layerTowerEquiv H hL).symm y ∧
      ∀ x, x ∈ W'.1 ↔ layerTowerEquiv H hL x ∈ W.1 := by
  have hb : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l :=
    ⟨inferInstance, RatFuncLinearPrimes.isFunField, inferInstance, inferInstance, hl, hl0⟩
  have hL : layerTowerEq H := twLayer k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hb H hH
  have hbF := twBase_towerLayerField hb H hH
  set e := layerTowerEquiv H hL with he
  let W' : towerPlace k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H) :=
    ⟨W.1.comap e.toRingHom, fun h => W.2.1 (by
        ext x
        simp only [ValuationSubring.mem_top, iff_true]
        have : e.symm x ∈ W.1.comap e.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
        simpa [ValuationSubring.mem_comap] using this),
      fun c => by
        show e (algebraMap (towerLayerField H) _ (algebraMap k (towerLayerField H) c)) ∈ W.1
        rw [he, layerTowerEquiv_alg]
        exact W.2.2 c⟩
  have hW' : ∀ x, x ∈ W'.1 ↔ e x ∈ W.1 := fun x => Iff.rfl
  obtain ⟨si, hsi, -⟩ := (canonical_inertia_generators k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H) hbF zr hzr W').1
  obtain ⟨g, hg⟩ := layerTowerAction_surjective H hL hH si
  have hgc : ∀ x', e (si x') = (g : MarkedLineGaloisGroup l a) (e x') := by
    intro x'
    apply Subtype.ext
    rw [← hg, layerTowerEquiv_coe, layerTowerAction_coe]
  have hgs : (g : MarkedLineGaloisGroup l a) ∈ twStab W := by
    intro x
    have h1 := hsi.1 (e.symm x)
    rw [hW', hW', hgc, RingEquiv.apply_symm_apply] at h1
    exact h1
  have hgy := hfix g ⟨hgs, g.2⟩
  refine ⟨hL, W', si, hsi, ?_, hW'⟩
  apply e.injective
  rw [hgc, RingEquiv.apply_symm_apply, hgy]

end LayerCanonicalGenerator
end G
end PadicSections
