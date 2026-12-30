import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.TestSetAtoms

variable {X ι : Type} [Fintype ι]

def atom (Y : Set X) (Yi : ι → Set X) (σ : Finset ι) : Set X := Y ∩ ⋂ i, if i ∈ σ then Yi i else (Yi i)ᶜ

theorem mem_atom {Y : Set X} {Yi : ι → Set X} {σ : Finset ι} {z : X} :
    z ∈ atom Y Yi σ ↔ z ∈ Y ∧ ∀ i, (z ∈ Yi i ↔ i ∈ σ) := by
  simp only [atom, Set.mem_inter_iff, Set.mem_iInter]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases h : i ∈ σ <;> simp [h]

theorem atom_subset {Y : Set X} {Yi : ι → Set X} (σ : Finset ι) : atom Y Yi σ ⊆ Y := Set.inter_subset_left

theorem isTest_atom [TopologicalSpace X] [T2Space X] {O Y : Set X} {Yi : ι → Set X} (hY : ArtinAllFields.Kron.IsTest O Y)
    (hYi : ∀ i, IsCompact (Yi i) ∧ IsOpen (Yi i)) (σ : Finset ι) : ArtinAllFields.Kron.IsTest O (atom Y Yi σ) := by
  have hcl : ∀ i, IsClosed (if i ∈ σ then Yi i else (Yi i)ᶜ) := fun i => by
    split_ifs
    · exact (hYi i).1.isClosed
    · exact (hYi i).2.isClosed_compl
  have hop : ∀ i, IsOpen (if i ∈ σ then Yi i else (Yi i)ᶜ) := fun i => by
    split_ifs
    · exact (hYi i).2
    · exact (hYi i).1.isClosed.isOpen_compl
  exact ⟨hY.compact.inter_right (isClosed_iInter hcl), hY.isOpen.inter (isOpen_iInter_of_finite hop),
    (atom_subset σ).trans hY.sub⟩

theorem disjoint_atom {Y : Set X} {Yi : ι → Set X} {σ σ' : Finset ι} (h : σ ≠ σ') : Disjoint (atom Y Yi σ) (atom Y Yi σ') := by
  refine Set.disjoint_left.2 fun z hz hz' => h ?_
  ext i
  rw [← (mem_atom.1 hz).2 i, (mem_atom.1 hz').2 i]

theorem iUnion_atom (Y : Set X) (Yi : ι → Set X) : (⋃ σ ∈ (Finset.univ : Finset (Finset ι)), atom Y Yi σ) = Y := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun σ _ => atom_subset σ) fun z hz => ?_
  refine Set.mem_iUnion₂.2 ⟨Finset.univ.filter fun i => z ∈ Yi i, Finset.mem_univ _, mem_atom.2 ⟨hz, fun i => ?_⟩⟩
  simp

theorem iUnion_atom_filter (Y : Set X) (Yi : ι → Set X) (i : ι) :
    (⋃ σ ∈ (Finset.univ.filter fun σ : Finset ι => i ∈ σ), atom Y Yi σ) = Y ∩ Yi i := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun σ hσ => fun z hz => ⟨atom_subset σ hz,
    ((mem_atom.1 hz).2 i).2 (Finset.mem_filter.1 hσ).2⟩) fun z hz => ?_
  refine Set.mem_iUnion₂.2 ⟨Finset.univ.filter fun i => z ∈ Yi i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hz.2⟩,
    mem_atom.2 ⟨hz.1, fun i => ?_⟩⟩
  simp

theorem pairwiseDisjoint_atom (Y : Set X) (Yi : ι → Set X) (s : Finset (Finset ι)) :
    (s : Set (Finset ι)).PairwiseDisjoint (atom Y Yi) := fun _ _ _ _ h => disjoint_atom h

end ArtinAllFieldsProofs.TestSetAtoms
