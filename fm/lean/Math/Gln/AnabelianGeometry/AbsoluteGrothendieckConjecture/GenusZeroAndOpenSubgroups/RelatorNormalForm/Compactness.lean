import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_cpt {V : Type} [Group V] [TopologicalSpace V] {X : Type} [TopologicalSpace X]
    [CompactSpace X] (K : Subgroup V → Set X)
    (hc : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → IsClosed (K N))
    (hne : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → (K N).Nonempty)
    (hmono : ∀ N N' : Subgroup V, IsOpen (N : Set V) → N.Normal → IsOpen (N' : Set V) → N'.Normal →
      N ≤ N' → K N ⊆ K N') :
    ∃ ξ, ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ξ ∈ K N := by
  let I : Type := {N : Subgroup V // IsOpen (N : Set V) ∧ N.Normal}
  have : Nonempty I := ⟨⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, inferInstance⟩⟩
  have hd : Directed (· ⊇ ·) fun i : I => K i.1 := by
    intro i j
    have := i.2.2
    have := j.2.2
    have ho : IsOpen ((i.1 ⊓ j.1 : Subgroup V) : Set V) := by
      rw [Subgroup.coe_inf]; exact i.2.1.inter j.2.1
    have hn : (i.1 ⊓ j.1 : Subgroup V).Normal := inferInstance
    exact ⟨⟨i.1 ⊓ j.1, ho, hn⟩, hmono _ _ ho hn i.2.1 i.2.2 inf_le_left,
      hmono _ _ ho hn j.2.1 j.2.2 inf_le_right⟩
  obtain ⟨ξ, hξ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i : I => K i.1) hd (fun i => hne _ i.2.1 i.2.2) (fun i => (hc _ i.2.1 i.2.2).isCompact)
    (fun i => hc _ i.2.1 i.2.2)
  exact ⟨ξ, fun N h1 h2 => Set.mem_iInter.1 hξ ⟨N, h1, h2⟩⟩

theorem a3_sep {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (z : V)
    (hz : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → z ∈ N) : z = 1 := by
  by_contra h
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := z)) (show (1 : V) ∈ ({z}ᶜ : Set V) from fun h' => h h'.symm)
  exact hH (hz (H : Subgroup V) H.toOpenSubgroup.isOpen H.isNormal') rfl

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
