import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.DecompositionWithCusps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.ClosedImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

theorem isTopologicalGroup_towerAutPairGroup : IsTopologicalGroup (TowerAutPairGroup l a) :=
  isTopologicalGroup_ringAutPairTopology (TowerAutPairSubgroup l a)

theorem towerPairGroup_t2Space : T2Space (TowerAutPairGroup l a) := by
  have : T2Space (HE.GK K) := krullTopology_t2
  exact ringAutPair_t2Space (TowerAutPairSubgroup l a)

theorem totallyDisconnected_towerAutPairGroup : TotallyDisconnectedSpace (TowerAutPairGroup l a) := by
  have : TotallyDisconnectedSpace (HE.GK K) := inferInstance
  exact totallyDisconnected_ringAutPairTopology (TowerAutPairSubgroup l a)

theorem compactSpace_towerAutPairGroup : CompactSpace (TowerAutPairGroup l a) := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  obtain ⟨t, ht, hs⟩ := exists_finite_orbit_towerAutPairGroup l a
  exact compactSpace_ringAutPairTopology (TowerAutPairSubgroup l a) t ht hs (isClosed_range_ringAutPairInvEmbedding l a)

theorem continuous_towerPairProj : Continuous (towerPairProj l a) :=
  continuous_ringAutPair_fst (TowerAutPairSubgroup l a)

variable {l a}

theorem towerPairProj_surjective (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (hF : ∀ g, FixesLineCoordinate l a (s g)) (hc : ∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x)) :
    Function.Surjective (towerPairProj l a) :=
  fun g => ⟨towerPairSection s hm hF hc g, rfl⟩

theorem continuous_towerPairSection (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (hF : ∀ g, FixesLineCoordinate l a (s g)) (hc : ∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x))
    (ho : ∀ x : MarkedLineTower l a, IsOpen {g : HE.GK K | s g x = x}) :
    Continuous (towerPairSection s hm hF hc) := by
  have h1 : ∀ y, s 1 y = y := fun y => by
    have h := hm 1 1 y
    rw [mul_one] at h
    exact (s 1).injective h.symm
  refine continuous_into_ringAutPairTopology (TowerAutPairSubgroup l a) _ continuous_id fun z => ?_
  let : TopologicalSpace (MarkedLineTower l a) := ⊥
  have : DiscreteTopology (MarkedLineTower l a) := ⟨rfl⟩
  refine continuous_discrete_rng.2 fun w => ?_
  by_cases hw : ∃ g0, s g0 z = w
  · obtain ⟨g0, rfl⟩ := hw
    have : (fun g : HE.GK K => (towerPairSection s hm hF hc g).1.2 z) ⁻¹' {s g0 z} =
        (fun g => g0⁻¹ * g) ⁻¹' {g : HE.GK K | s g z = z} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      show s g z = s g0 z ↔ s (g0⁻¹ * g) z = z
      rw [hm]
      constructor
      · intro h
        rw [h, ← hm, inv_mul_cancel, h1]
      · intro h
        have h2 := congrArg (s g0) h
        rwa [← hm, mul_inv_cancel, h1] at h2
    rw [this]
    exact (ho z).preimage (continuous_const.mul continuous_id)
  · have : (fun g : HE.GK K => (towerPairSection s hm hF hc g).1.2 z) ⁻¹' {w} = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hw ⟨g, h⟩
    rw [this]
    exact isOpen_empty

end HR
end G
end PadicSections
