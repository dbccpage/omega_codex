import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.ShrinkingSubgroup

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
open Set

theorem exists_continuous_section_extending (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (π : E →* G) (C : Set G) (s0 : C → E)
    (hπ : Continuous π) (hs : Function.Surjective π) (hC : IsClosed C) (hs0 : Continuous s0)
    (hs0π : ∀ c : C, π (s0 c) = c) :
    ∃ s : G → E, Continuous s ∧ (∀ g : G, π (s g) = g) ∧ ∀ c : C, s c = s0 c := by
  obtain ⟨Z, -, hmin⟩ := zorn_superset_nonempty {Z : Set E | ∃ N, IsClosedCosetFibred π C s0 Z N}
    (fun c hc hch hne => ⟨⋂₀ c, isClosedCosetFibred_sInter_chain hπ c hc hch hne, fun _ hs => sInter_subset_of_mem hs⟩)
    univ ⟨_, good_univ π C s0 hπ hs⟩
  obtain ⟨N, hN⟩ := hmin.prop
  have hbot : N = ⊥ := by
    by_contra hne
    obtain ⟨n, hn, hn1⟩ := N.bot_or_exists_ne_one.resolve_left hne
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := n)) (show (1 : E) ∈ ({n}ᶜ : Set E) from fun h => hn1 h.symm)
    obtain ⟨Z', N', hg, hsub, hnot⟩ := exists_isClosedCosetFibred_ssubset hπ hC hs0 hs0π hN U.toSubgroup U.isOpen' hn
      (fun h => hU h rfl)
    exact hnot (hmin.2 ⟨N', hg⟩ hsub)
  subst hbot
  exact exists_section_of_isClosedCosetFibred_bot hπ hs0π hN

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
