import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Kernel

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Function Set Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Nonempty ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {K : ι → Type} [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, IsTopologicalGroup (K i)]
  [∀ i, CompactSpace (K i)]

omit [IsTopologicalGroup H] in
theorem ext_of_map [∀ i, TotallyDisconnectedSpace (K i)] (f : ∀ i, H →ₜ* K i)
    (hd : Directed (· ≥ ·) fun i => (f i).toMonoidHom.ker)
    (hf : ∀ x, (∀ i, f i x = 1) → x = 1) {a b : Iwasawa p H}
    (h : ∀ i, map p (f i) a = map p (f i) b) : a = b := by
  refine ext fun N => ?_
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace (V := fun i => f i ⁻¹' {1}) hd
    (fun i => isClosed_singleton.preimage (map_continuous (f i)))
    (N.isOpen.mem_nhdsSet.2 fun x hx => hf x (mem_iInter.1 hx) ▸ one_mem _)
  rw [← sub_eq_zero, ← map_sub]
  exact proj_eq_zero_of_map_eq_zero (f := f i) (fun _ hx => hi hx) (by rw [map_sub, h, sub_self])

theorem mem_range_map_of_directed [T2Space H] {H' : Type} [Group H'] [TopologicalSpace H']
    [IsTopologicalGroup H'] [CompactSpace H'] (f : H' →ₜ* H) (g : ∀ i, K i →ₜ* H)
    (hd : Directed (· ⊇ ·) fun i => range (g i)) (hf : ⋂ i, range (g i) ⊆ range f) {a : Iwasawa p H}
    (ha : ∀ i, a ∈ range (map p (g i))) : a ∈ range (map p f) := by
  refine (mem_range_map_iff f a).2 fun N y hy => ?_
  have hopen : IsOpen {x : H | ∃ z, (f z : H ⧸ N.toSubgroup) = x} :=
    (isOpen_discrete (range fun z => (f z : H ⧸ N.toSubgroup))).preimage QuotientGroup.continuous_mk
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace hd
    (fun i => (isCompact_range (map_continuous (g i))).isClosed)
    (hopen.mem_nhdsSet.2 fun x hx => (hf hx).imp fun _ => congr_arg _)
  obtain ⟨x, rfl⟩ := (mem_range_map_iff (g i) a).1 (ha i) N y hy
  exact hi ⟨x, rfl⟩

variable [Preorder ι] [IsDirectedOrder ι]

omit [∀ i, IsTopologicalGroup (K i)] [∀ i, CompactSpace (K i)] in
theorem exists_map_eq_of_mem_range (f : ∀ i, H →ₜ* K i) (t : ∀ i j, i ≤ j → K j →ₜ* K i)
    (hf : ∀ i j h x, t i j h (f j x) = f i x) (a : ∀ i, Iwasawa p (K i))
    (ha : ∀ i j h, map p (t i j h) (a j) = a i) (hr : ∀ i, a i ∈ range (map p (f i))) :
    ∃ b, ∀ i, map p (f i) b = a i := by
  have hclosed (i) : IsClosed {b | map p (f i) b = a i} :=
    isClosed_eq (continuous_map _) continuous_const
  refine nonempty_iInter.1 (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => {b | map p (f i) b = a i}) (directed_of_isDirected_le fun i j h b hb => ?_) hr
    (fun i => (hclosed i).isCompact) hclosed)
  rw [mem_ofPred, ← ha i j h, ← hb, map_map, ContinuousMonoidHom.ext (f := .comp _ _) (hf i j h)]

theorem exists_map_eq [∀ i, T2Space (K i)] (f : ∀ i, H →ₜ* K i) (t : ∀ i j, i ≤ j → K j →ₜ* K i)
    (hf : ∀ i j h x, t i j h (f j x) = f i x)
    (ht : ∀ i j l h h' y, t i j h (t j l h' y) = t i l (h.trans h') y)
    (hH : ∀ y : ∀ i, K i, (∀ i j h, t i j h (y j) = y i) → ∃ x, ∀ i, f i x = y i)
    (a : ∀ i, Iwasawa p (K i)) (ha : ∀ i j h, map p (t i j h) (a j) = a i) :
    ∃ b, ∀ i, map p (f i) b = a i := by
  classical
  refine exists_map_eq_of_mem_range f t hf a ha fun i => ?_
  have : Nonempty {j // i ≤ j} := ⟨i, le_rfl⟩
  have : IsDirectedOrder {j // i ≤ j} :=
    ⟨fun j k => (exists_ge_ge j.1 k.1).elim fun l h => ⟨⟨l, j.2.trans h.1⟩, h⟩⟩
  refine mem_range_map_of_directed (f i) (fun j : {j // i ≤ j} => t i j j.2)
    (directed_of_isDirected_le fun j l h => range_subset_iff.2 fun y => ⟨_, ht i j l j.2 h y⟩)
    (fun y hy => ?_) fun j => ⟨a j, ha i j j.2⟩
  let C (j : {j // i ≤ j}) : Set (∀ k, K k) := {z | z i = y ∧ ∀ k l h, l ≤ j.1 → t k l h (z l) = z k}
  have hclosed (j) : IsClosed (C j) := by
    simp only [C, ofPred_and, ofPred_forall]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))
  have hne (j) : (C j).Nonempty := by
    obtain ⟨w, hw⟩ := mem_iInter.1 hy j
    exact ⟨fun k => if h : k ≤ j.1 then t k j h w else 1, by simpa [j.2] using hw,
      fun k l h hl => by simp [hl, h.trans hl, ht]⟩
  obtain ⟨z, hz⟩ := nonempty_iInter.1 (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (directed_of_isDirected_le fun _ _ hj _ hz => ⟨hz.1, fun k l h hl => hz.2 k l h (hl.trans hj)⟩) hne
    (fun j => (hclosed j).isCompact) hclosed)
  obtain ⟨x, hx⟩ := hH z fun k l h => (exists_ge_ge i l).elim fun j hj => (hz ⟨j, hj.1⟩).2 k l h hj.2
  exact ⟨x, (hx i).trans (hz ⟨i, le_rfl⟩).1⟩

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
