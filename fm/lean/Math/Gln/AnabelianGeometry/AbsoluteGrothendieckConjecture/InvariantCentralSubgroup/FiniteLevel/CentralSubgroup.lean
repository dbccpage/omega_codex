import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem wtY_isWeight (X : Type) [Finite X] : IsLocallyFinitePositiveWeight (wtY (X := X)) := by
  refine ⟨fun y => ?_, fun n => ?_⟩
  · rcases y with _ | ⟨x, j⟩ <;> simp [wtY]
  · have hf : (({none} : Set (Option (X × ℕ))) ∪ some '' (Set.univ ×ˢ Set.Iic n)).Finite :=
      (Set.finite_singleton _).union ((Set.finite_univ.prod (Set.finite_Iic n)).image _)
    refine hf.subset ?_
    rintro (_ | ⟨x, j⟩) h
    · exact Or.inl rfl
    · refine Or.inr ⟨(x, j), ⟨trivial, ?_⟩, rfl⟩
      simp only [Set.mem_setOf_eq, wtY] at h
      show j ≤ n
      omega

theorem Mag_of (h1 : SurfaceGroupHnnPresentation l) (h2 : TruncatedExpansionsOfPresentation l) (h3 : AuxiliaryGroupStatement l) : SurfaceGroupMagnusLeadingForms l := by
  intro G _ _ _ _ _ _ hp hs
  obtain ⟨X, _, A, B, x, c, hH⟩ := h1 G hp hs
  obtain ⟨τ, hτ⟩ := h2 G X A B x c hp hH
  obtain ⟨K, ld, hL⟩ := h3 G _ wtY τ (wtY_isWeight X) hτ
  exact ⟨_, wtY, K, ld, wtY_isWeight X, hL⟩

theorem topologicallyFG_of_proP_surface (h1 : SurfaceGroupHnnPresentation l) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hp : ProP l G)
    (hs : Surf l (⊤ : Subgroup G)) : Tfg G := by
  obtain ⟨X, _, A, B, x, c, hH⟩ := h1 G hp hs
  exact ⟨_, (Set.toFinite {A, B}).union (Set.finite_range x), hH.2.2.1⟩

theorem exists_invariant_central_subgroup_pair (h1 : SurfaceGroupHnnPresentation l) (hM : SurfaceGroupMagnusLeadingForms l) (hA : AssemblyStatement l) (hI : ExistsCompleteCurveInstance l)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] (act : Φ →* MulAut G) (N : Subgroup Φ)
    (ι : Type) [Finite ι] (B B' : ι → Subgroup G) (U : Subgroup G)
    (hp : ProP l G) (hs : Surf l (⊤ : Subgroup G)) (hN : N.Normal) (hi : ¬ l ∣ N.index)
    (ht : ∀ π ∈ N, Tr l (act π).toMonoidHom) (hc : ∀ π : Φ, Continuous (act π))
    (hB : ∀ i : ι, IsClosed (B' i : Set G) ∧ B' i ≤ Der G ∧ ¬ IsProcyclicSubgroup (B' i)) (hle : ∀ i : ι, B' i ≤ B i)
    (hU : IsOpen (U : Set G)) : ∃ M C : Subgroup G, Cen l act B U M C := by
  obtain ⟨Y, wt, K, ld, hw, hL⟩ := hM G hp hs
  obtain ⟨M, C, h⟩ := hA G Φ act N (Option ι) (fun o => o.elim (Der G) B') U Y wt K ld hw hL
    (topologicallyFG_of_proP_surface l h1 G hp hs) hN hi ht hc (by
      rintro (_ | i)
      · exact ⟨Subgroup.isClosed_topologicalClosure _, le_rfl, hI G hs⟩
      · exact hB i) hU
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨M, C, a1, a2, a3, a4, a5, a6, a7, a8, fun i g c hc => ?_⟩
  obtain ⟨b, hb, h⟩ := a9 (some i) g c hc
  exact ⟨b, hle i hb, h⟩

theorem acts_trivially_of_mem_bot {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P]
    (act : P →* MulAut G) : ∀ π ∈ (⊥ : Subgroup P), Tr l (act π).toMonoidHom := by
  intro π hπ t _ x
  rw [Subgroup.mem_bot] at hπ
  simp [hπ]

theorem invariantCentralInCommutator_of_leadingForms (h1 : SurfaceGroupHnnPresentation l) (hM : SurfaceGroupMagnusLeadingForms l) (hA : AssemblyStatement l) (hI : ExistsCompleteCurveInstance l) :
    InvariantCentralInCommutator l := by
  intro G _ _ _ _ _ _ P _ _ act ι _ B U hp hs hP hc hB hU
  exact exists_invariant_central_subgroup_pair l h1 hM hA hI G P act ⊥ ι B B U hp hs inferInstance (by simpa using hP)
    (acts_trivially_of_mem_bot l act) hc hB (fun _ => le_rfl) hU

theorem openSubgroupFormulation_of_leadingForms (h1 : SurfaceGroupHnnPresentation l) (hM : SurfaceGroupMagnusLeadingForms l) (hA : AssemblyStatement l) (hI : ExistsCompleteCurveInstance l) :
    FormStatement l := by
  intro G _ _ _ _ _ _ P _ _ act ι _ B U hp hs hP hc hB hU
  refine exists_invariant_central_subgroup_pair l h1 hM hA hI G P act ⊥ ι B (fun i => (⁅B i, B i⁆ : Subgroup G).topologicalClosure) U
    hp hs inferInstance (by simpa using hP) (acts_trivially_of_mem_bot l act) hc (fun i => ⟨Subgroup.isClosed_topologicalClosure _,
      Subgroup.topologicalClosure_mono (Subgroup.commutator_mono le_top le_top), (hB i).1⟩) (fun i => ?_) hU
  refine Subgroup.topologicalClosure_minimal _ ?_ (hB i).2
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

theorem FormO_of (h1 : SurfaceGroupHnnPresentation l) (hM : SurfaceGroupMagnusLeadingForms l) (hA : AssemblyStatement l) (hI : ExistsCompleteCurveInstance l)
    (hS : NonProcyclicMeetsCommutator l) : InvariantCentralNonProcyclic l := by
  intro G _ _ _ _ _ _ Φ _ act N ι _ B U hp hs hN hi ht hc hB hU
  refine exists_invariant_central_subgroup_pair l h1 hM hA hI G Φ act N ι B (fun i => B i ⊓ Der G) U hp hs hN hi ht hc
    (fun i => ⟨?_, inf_le_right, hS G hp hs _ (hB i).1 (hB i).2⟩) (fun _ => inf_le_left) hU
  rw [Subgroup.coe_inf]
  exact (hB i).1.inter (Subgroup.isClosed_topologicalClosure _)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
