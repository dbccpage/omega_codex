import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.SeparationOfPlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.RootExistsKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerPrimeRootExists_holds : TowerPrimeRootExists := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs f
  obtain ⟨hk, hch, hL, hA, halg, -⟩ := hs
  have hl0 : ((l : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro hdv
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 hdv).symm
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, zero_pow hl.ne_zero⟩
  obtain ⟨H, hH, hfH⟩ := placesSeparatedByLayer_layer l k L A f
  have hb : twBase k L A l := ⟨hk, hL, hA, halg, hl, hl0⟩
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  letI := layerConstantAlgebra H
  have hF : IsFunField k (towerLayerField H) := isFunField_openLayer hk hL H hH
  have hK := (towerKummerTheory_of_layerTowerEqTower twLayer k L A l Set.univ hb z hz H hH 1).1
  let f0 : towerLayerField H := ⟨f, hfH⟩
  have hf0 : f0 ≠ 0 := fun h => hf (by simpa [f0] using congrArg Subtype.val h)
  obtain ⟨D, hD⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).2 f0 hf0
  have : Algebra.IsAlgebraic L (towerLayerField H) := inferInstance
  have hmem : Units.mk0 f0 hf0 ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ 1) := by
    refine ⟨D, hD, fun V hV => absurd ?_ hV⟩
    refine ⟨⟨V.1.comap (algebraMap L (towerLayerField H)), fun c => V.2.1 c,
      valuationSubring_comap_ne_top_of_isAlgebraic inferInstance V.1 V.2.2⟩, Set.mem_univ _, rfl⟩
  obtain ⟨y, hy⟩ := hK _ hmem
  exact ⟨y, by simpa [pow_one, f0] using hy⟩

end G
end PadicSections

end
