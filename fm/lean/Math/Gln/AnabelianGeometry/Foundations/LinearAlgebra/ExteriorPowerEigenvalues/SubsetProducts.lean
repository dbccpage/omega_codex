import Mathlib

namespace PadicSections
namespace G
namespace SubsetProductMultisets

open Set.powersetCard

theorem univ_sets (k n : ℕ) :
    (Finset.univ : Finset (Set.powersetCard (Fin k) n)).val.map (fun s : Set.powersetCard (Fin k) n => s.1.val) =
      (Finset.univ : Finset (Fin k)).val.powersetCard n := by
  rw [Multiset.Nodup.ext]
  · intro u
    rw [Multiset.mem_map, Multiset.mem_powersetCard]
    constructor
    · rintro ⟨s, -, rfl⟩
      exact ⟨(Finset.val_le_iff.mpr (Finset.subset_univ _)), card_eq s⟩
    · rintro ⟨hu, hc⟩
      have hnd : u.Nodup := Multiset.nodup_of_le hu Finset.univ.nodup
      refine ⟨⟨⟨u, hnd⟩, mem_iff.mpr hc⟩, Finset.mem_univ_val _, rfl⟩
  · refine Multiset.Nodup.map ?_ Finset.univ.nodup
    intro s t h
    exact Subtype.ext (Finset.val_inj.mp h)
  · exact Finset.univ.nodup.powersetCard

theorem ms {F : Type} [CommMonoid F] (k n : ℕ) (d : Fin k → F) :
    (Finset.univ : Finset (Set.powersetCard (Fin k) n)).val.map (fun s : Set.powersetCard (Fin k) n => ∏ i, d (ofFinEmbEquiv.symm s i)) =
      ((Finset.univ.val.map d).powersetCard n).map Multiset.prod := by
  have h1 : ∀ s : Set.powersetCard (Fin k) n, ∏ i, d (ofFinEmbEquiv.symm s i) = ((s : Finset (Fin k)).val.map d).prod := by
    intro s
    rw [← Finset.prod_eq_multiset_prod (s : Finset (Fin k)) d, ← Finset.prod_coe_sort (s : Finset (Fin k)) d]
    exact Fintype.prod_equiv ((s : Finset (Fin k)).orderIsoOfFin (card_eq s)).toEquiv (fun i => d (ofFinEmbEquiv.symm s i)) (fun x => d x.1) (fun i => rfl)
  simp_rw [h1]
  rw [Multiset.powersetCard_map, Multiset.map_map, ← univ_sets, Multiset.map_map]
  rfl

end SubsetProductMultisets
end G
end PadicSections
