import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open MulAction
noncomputable section

theorem tr_lim {F X : Type} [Group F] [TopologicalSpace F] [TopologicalSpace X] [CompactSpace X]
    (K : Subgroup F → Set X) (hcl : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → IsClosed (K W))
    (hne : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → (K W).Nonempty)
    (hmono : ∀ W W' : Subgroup F, W ≤ W' → K W ⊆ K W') :
    ∃ x, ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → x ∈ K W := by
  let ι := {W : Subgroup F // W.Normal ∧ IsOpen (W : Set F)}
  have : Nonempty ι := ⟨⟨⊤, inferInstance, by rw [Subgroup.coe_top]; exact isOpen_univ⟩⟩
  let t : ι → Set X := fun i => K i.1
  have hdir : Directed (· ⊇ ·) t := by
    intro i j
    refine ⟨⟨i.1 ⊓ j.1, ?_, ?_⟩, hmono _ _ inf_le_left, hmono _ _ inf_le_right⟩
    · have := i.2.1
      have := j.2.1
      infer_instance
    · rw [Subgroup.coe_inf]
      exact i.2.2.inter j.2.2
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir
    (fun i => hne _ i.2.1 i.2.2) (fun i => (hcl _ i.2.1 i.2.2).isCompact) (fun i => hcl _ i.2.1 i.2.2)
  rw [Set.mem_iInter] at hx
  exact ⟨x, fun W hW hWo => hx ⟨W, hW, hWo⟩⟩

section
variable {F X : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TopologicalSpace X] [T2Space X] [MulAction F X] [ContinuousSMul F X]

theorem tr_sep [T2Space F] [TotallyDisconnectedSpace F] (x y : X)
    (h : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → ∃ w ∈ W, w • x = y) : y = x := by
  by_contra hne
  have hU : IsOpen {g : F | g • x ≠ y} :=
    isOpen_compl_singleton.preimage (continuous_id.smul continuous_const)
  have h1 : (1 : F) ∈ {g : F | g • x ≠ y} := by
    show (1 : F) • x ≠ y
    rw [one_smul]
    exact fun e => hne e.symm
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  obtain ⟨w, hw, hwx⟩ := h H.toSubgroup H.isNormal' H.isOpen'
  exact hH hw hwx

theorem tr_closed (W : Subgroup F) (hWc : IsClosed (W : Set F)) (f h : X → X) (hf : Continuous f)
    (hh : Continuous h) : IsClosed {x | ∃ w ∈ W, w • f x = h x} := by
  have hS : IsClosed {z : F × X | z.1 ∈ W ∧ z.1 • f z.2 = h z.2} :=
    (hWc.preimage continuous_fst).inter
      (isClosed_eq (continuous_fst.smul (hf.comp continuous_snd)) (hh.comp continuous_snd))
  have e : {x | ∃ w ∈ W, w • f x = h x} = Prod.snd '' {z : F × X | z.1 ∈ W ∧ z.1 • f z.2 = h z.2} := by
    ext x
    constructor
    · rintro ⟨w, hw, e⟩
      exact ⟨(w, x), ⟨hw, e⟩, rfl⟩
    · rintro ⟨⟨w, x⟩, ⟨hw, e⟩, rfl⟩
      exact ⟨w, hw, e⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hS
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
