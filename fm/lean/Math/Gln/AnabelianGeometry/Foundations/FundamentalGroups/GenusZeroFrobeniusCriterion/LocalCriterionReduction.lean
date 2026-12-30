import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

theorem fr0Loc0_of (h : FrobeniusCriterionSufficiency) (hi : Fr0Inst) (hyp496 : ∀ (K : Type) [Field K] [NumberField K] (l n : ℕ)
    (hn : 3 ≤ n) (a : Fin n → Option (HE.Cl K)) (ze : ℕ → HE.Cl K), l.Prime → PtNorm a → Fixed a →
    IsCompatiblePrimitiveRootsOfUnity l ze → ∃ c0 : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c0 ∧ Canon0 l hn a ze c0)
    (hkeeps : ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K))
      (c0 : Fin n → (towerPairProj l a).ker), l.Prime → Fixed a → CuspsGenerateInertia l a c0 →
      GenusZeroNumberField.Keeps (towerPairProj l a) c0)
    (hsurj : GaloisLiftsToTower) : Fr0Loc0 := by
  intro l n hl hn K _ _ a ha hf ze hze E' _ _ _ _ _ _ π' hπ'c hπ's c' hk' S hS hinn' hloc
  obtain ⟨c, hc, hcan⟩ := hyp496 K l n hn a ze hl ha hf hze
  obtain ⟨Sa, hSa, hinn, hfr⟩ := hi l n hl hn K a ha hf ze hze c hc hcan
  have : IsTopologicalGroup (TowerAutPairGroup l a) := isTopologicalGroup_towerAutPairGroup l a
  have : CompactSpace (TowerAutPairGroup l a) := compactSpace_towerAutPairGroup l a
  have : T2Space (TowerAutPairGroup l a) := towerPairGroup_t2Space l a
  have : TotallyDisconnectedSpace (TowerAutPairGroup l a) := totallyDisconnected_towerAutPairGroup l a
  refine ⟨c, hc, hcan, ?_⟩
  refine h l n hl hn K (TowerAutPairGroup l a) E' (towerPairProj l a) π' (continuous_towerPairProj l a)
    (hsurj K l n a hl hf) hπ'c hπ's c c' (hkeeps K l n a c hl hf hc) hk' ze hze (S ∪ Sa)
    (hS.union hSa) (inertiaInnerOutside_mono _ hinn Set.subset_union_right)
    (inertiaInnerOutside_mono _ hinn' Set.subset_union_left) (fun u hu hb => ?_)
  obtain ⟨hl0, hfa⟩ := hfr u hu (fun hm => hb (Or.inr hm))
  obtain ⟨-, hfb⟩ := hloc u hu (fun hm => hb (Or.inl hm))
  refine ⟨hl0, abar u a, abar u a, hfa, hfb, RingEquiv.refl _, fun m => rfl, fun i => ?_⟩
  cases abar u a i <;> rfl

end G
end PadicSections
