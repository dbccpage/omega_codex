import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.FiniteGaloisLayersKummer
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.IteratedCongruencesKummer
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem comap_towerPlace_layer_ne_top (M : IntermediateField L (twT k L A l S)) (W : towerPlace k L A l S)
    (x : HPlace k L) (hx : W.1.comap (algebraMap L (twT k L A l S)) = x.1) (t : L)
    (ht : IsUnif x t) : W.1.comap (algebraMap M (twT k L A l S)) ≠ ⊤ := by
  intro h
  have ht0 : x.1.valuation t ≠ 0 := Voc_unif_ne_zero x ht
  have hmem : algebraMap L M t⁻¹ ∈ W.1.comap (algebraMap M (twT k L A l S)) := by
    rw [h]; exact ValuationSubring.mem_top _
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at hmem
  have h2 : t⁻¹ ∈ x.1 := by rw [← hx]; exact hmem
  rw [← x.1.valuation_le_one_iff, map_inv₀] at h2
  have := (inv_le_one₀ (zero_lt_iff.2 ht0)).1 h2
  exact absurd ht.1 (not_lt.2 this)

theorem const_mem_comap_towerPlace_layer (M : IntermediateField L (twT k L A l S)) (W : towerPlace k L A l S) (c : k) :
    algebraMap L M (algebraMap k L c) ∈ W.1.comap (algebraMap M (twT k L A l S)) := by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact W.2.2 c

theorem comap_comap_towerPlace_layer_eq (M : IntermediateField L (twT k L A l S)) (W : towerPlace k L A l S)
    (x : HPlace k L) (hx : W.1.comap (algebraMap L (twT k L A l S)) = x.1) :
    (W.1.comap (algebraMap M (twT k L A l S))).comap (algebraMap L M) = x.1 := by
  rw [← hx]
  ext a
  simp only [ValuationSubring.mem_comap]
  rw [← IsScalarTower.algebraMap_apply]

theorem restrictNormalHom_mem_comap_towerPlace_iff (M : IntermediateField L (twT k L A l S)) [Normal L M]
    (W : towerPlace k L A l S) (g : towerGaloisGroup₂ k L A l S) (hg : g ∈ twStab W) (a : M) :
    AlgEquiv.restrictNormalHom M g a ∈ W.1.comap (algebraMap M (twT k L A l S)) ↔
      a ∈ W.1.comap (algebraMap M (twT k L A l S)) := by
  simp only [ValuationSubring.mem_comap]
  change algebraMap M _ (g.restrictNormal M a) ∈ W.1 ↔ _
  rw [AlgEquiv.restrictNormal_commutes]
  exact hg _

theorem tower_restrictNormalHom_eq_one_iff (M : IntermediateField L (twT k L A l S)) [Normal L M]
    (g : towerGaloisGroup₂ k L A l S) :
    AlgEquiv.restrictNormalHom M g = 1 ↔ ∀ y ∈ M, g y = y := by
  constructor
  · intro h y hy
    have := AlgEquiv.restrictNormal_commutes g M ⟨y, hy⟩
    change _ = g y at this
    rw [← this]
    change ((g.restrictNormal M ⟨y, hy⟩ : M) : twT k L A l S) = y
    rw [show g.restrictNormal M = AlgEquiv.restrictNormalHom M g from rfl, h]
    rfl
  · intro h
    refine AlgEquiv.ext fun a => Subtype.ext ?_
    change ((g.restrictNormal M a : M) : twT k L A l S) = a
    have := AlgEquiv.restrictNormal_commutes g M a
    change _ = g a at this
    exact this.trans (h _ a.2)

end G
end PadicSections

end
