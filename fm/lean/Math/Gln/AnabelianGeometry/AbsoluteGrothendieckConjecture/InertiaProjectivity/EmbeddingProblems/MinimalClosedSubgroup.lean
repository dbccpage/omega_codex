import Mathlib

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding

theorem min_lc {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group X]
    (f : G →* X) (V : Subgroup G) (hV : IsOpen (V : Set G)) (hk : ∀ v ∈ V, f v = 1) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (V : Set G), hV.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp
  · intro y hy
    have h1 : f (x⁻¹ * y) = 1 := hk _ hy
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm

def closedSurjectingSubgroups {E T : Type*} [Group E] [TopologicalSpace E] [Group T] (π : E →* T) :
    Set (Subgroup E) :=
  {S | IsClosed (S : Set E) ∧ ∀ σ : T, ∃ e ∈ S, π e = σ}

theorem min_chain {E T : Type*} [Group E] [TopologicalSpace E] [CompactSpace E]
    [Group T] [TopologicalSpace T] [T1Space T] (π : E →* T) (hc : Continuous π)
    (hs : Function.Surjective π) (c : Set (Subgroup E)) (hcs : c ⊆ closedSurjectingSubgroups π)
    (hch : IsChain (· ≤ ·) c) : ∃ lb ∈ closedSurjectingSubgroups π, ∀ S ∈ c, lb ≤ S := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊤, ⟨by simp, fun σ => by obtain ⟨e, he⟩ := hs σ; exact ⟨e, Subgroup.mem_top e, he⟩⟩,
      fun S hS => absurd hS (Set.notMem_empty S)⟩
  refine ⟨sInf c, ⟨?_, ?_⟩, fun S hS => sInf_le hS⟩
  · rw [Subgroup.coe_sInf]
    exact isClosed_biInter fun S hS => (hcs hS).1
  · intro σ
    have : Nonempty c := hne.to_subtype
    have hcl : ∀ S : c, IsClosed (((S : Subgroup E) : Set E) ∩ π ⁻¹' {σ}) := fun S =>
      (hcs S.2).1.inter (isClosed_singleton.preimage hc)
    have := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun S : c => ((S : Subgroup E) : Set E) ∩ π ⁻¹' {σ}) ?_ ?_ (fun S => (hcl S).isCompact) hcl
    · obtain ⟨e, he⟩ := this
      rw [Set.mem_iInter] at he
      refine ⟨e, ?_, (he ⟨_, hne.some_mem⟩).2⟩
      rw [Subgroup.mem_sInf]
      exact fun S hS => (he ⟨S, hS⟩).1
    · intro S S'
      rcases hch.total S.2 S'.2 with h | h
      · exact ⟨S, subset_rfl, Set.inter_subset_inter_left _ h⟩
      · exact ⟨S', Set.inter_subset_inter_left _ h, subset_rfl⟩
    · intro S
      obtain ⟨e, he, hσ⟩ := (hcs S.2).2 σ
      exact ⟨e, he, hσ⟩

theorem exists_minimal_closedSurjectingSubgroups {E T : Type*} [Group E] [TopologicalSpace E] [CompactSpace E]
    [Group T] [TopologicalSpace T] [T1Space T] (π : E →* T) (hc : Continuous π)
    (hs : Function.Surjective π) : ∃ S, Minimal (· ∈ closedSurjectingSubgroups π) S :=
  (@zorn_le₀ (Subgroup E)ᵒᵈ _ (closedSurjectingSubgroups π)) fun c cS hch =>
    min_chain π hc hs c cS hch.symm

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
