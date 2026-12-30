import Mathlib
set_option autoImplicit false
open Topology
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability

theorem co_countable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] :
    {O : Set X | IsOpen O ∧ IsCompact O}.Countable := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  refine ((Set.countable_ofPred_finite_subset hbc).image Set.sUnion).mono ?_
  rintro O ⟨hO, hK⟩
  have hcov : O ⊆ ⋃ i : {s // s ∈ b ∧ s ⊆ O}, i.1 := fun x hx => by
    obtain ⟨s, hs, hxs, hsO⟩ := hb.exists_subset_of_mem_open hx hO
    exact Set.mem_iUnion.2 ⟨⟨s, hs, hsO⟩, hxs⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : {s // s ∈ b ∧ s ⊆ O} => i.1)
    (fun i => hb.isOpen i.2.1) hcov
  refine ⟨(t.image Subtype.val : Finset (Set X)), ⟨Finset.finite_toSet _, fun s hs => ?_⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs; exact i.2.1
  · apply Set.Subset.antisymm
    · rintro x ⟨s, hs, hxs⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs; exact i.2.2 hxs
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact ⟨i.1, Finset.mem_image.2 ⟨i, hi, rfl⟩, hxi⟩

def ind {X : Type} (O : Set X) : X → ℂ := O.indicator fun _ => 1

theorem lc_span {X : Type} [TopologicalSpace X] (h : X → ℂ) (hl : IsLocallyConstant h) (hc : HasCompactSupport h) :
    h ∈ Submodule.span ℂ (ind '' {O : Set X | IsOpen O ∧ IsCompact O}) := by
  have hfin : (h '' tsupport h).Finite := by
    obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover (fun x : X => h ⁻¹' {h x})
      (fun x => hl.isOpen_fiber _) (fun x _ => Set.mem_iUnion.2 ⟨x, rfl⟩)
    refine (t.finite_toSet.image h).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
    exact ⟨x, hx, hyx.symm⟩
  have e : h = ∑ c ∈ hfin.toFinset.erase 0, c • ind (h ⁻¹' {c}) := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : h x = 0
    · rw [hx]; refine (Finset.sum_eq_zero fun c hcs => ?_).symm
      have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hcs
      simp only [Pi.smul_apply, ind, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hx]
      rw [if_neg (Ne.symm hc0), smul_zero]
    · have hmem : h x ∈ hfin.toFinset.erase 0 :=
        Finset.mem_erase.2 ⟨hx, hfin.mem_toFinset.2 ⟨x, subset_tsupport _ hx, rfl⟩⟩
      rw [Finset.sum_eq_single (h x)]
      · simp [ind, Set.indicator]
      · intro c _ hcx
        simp only [Pi.smul_apply, ind, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
        rw [if_neg (Ne.symm hcx), smul_zero]
      · intro hn; exact absurd hmem hn
  rw [e]
  refine Submodule.sum_mem _ fun c hcs => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨hl.isOpen_fiber _, ?_⟩, rfl⟩)
  have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hcs
  refine hc.isCompact.of_isClosed_subset (isClosed_singleton.preimage hl.continuous) fun x hx => ?_
  refine subset_tsupport _ ?_
  show h x ≠ 0
  rw [show h x = c from hx]; exact hc0

theorem ind_lc {X : Type} [TopologicalSpace X] [T2Space X] {O : Set X} (hO : IsOpen O ∧ IsCompact O) :
    IsLocallyConstant (ind O) ∧ HasCompactSupport (ind O) := by
  refine ⟨?_, HasCompactSupport.intro hO.2 fun x hx => Set.indicator_of_notMem hx _⟩
  exact (LocallyConstant.indicator (LocallyConstant.const X (1:ℂ)) ⟨hO.2.isClosed, hO.1⟩).isLocallyConstant

end ArtinGaloisProofs.SpectralMeasureMeasurability
