import Gln.AnabelianGeometry.CoveringTowers.Action.Basic
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Limit

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p : ℕ} [Fact p.Prime] {E : ProfiniteGrp.{0}} {ι : Type} [Nonempty ι] {U : ι → Subgroup E}
  {W : Subgroup E}

theorem layer_eq_one_of_iInf (hU : ∀ i, IsClosed (U i : Set E)) (hd : Directed (· ≥ ·) U)
    (hW : ⨅ i, U i = W) {v : Layer W} (h : ∀ i, move W (U i) 1 v = 1) : v = 1 := by
  obtain ⟨x, rfl⟩ := Layer.mk_surjective W v
  refine Layer.mk_eq_one_iff.2 (Profinite.mem_of_forall_mem_sup (isClosed_derived_succ W 0) fun N => ?_)
  obtain ⟨i, hi⟩ : ∃ i, (U i : Set E) ⊆ ↑(W ⊔ N.toSubgroup) :=
    exists_subset_nhds_of_compactSpace hd hU <|
      (Subgroup.isOpen_mono le_sup_right N.isOpen).mem_nhdsSet.2 fun y hy =>
        Subgroup.mem_sup_left (hW ▸ Subgroup.mem_iInf.2 (Set.mem_iInter.1 hy))
  have hx := h i
  rw [move_one (hW ▸ iInf_le U i), Layer.inclusion_mk, Layer.mk_eq_one_iff] at hx
  have : DiscreteTopology (E ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  rw [← Profinite.ker_quotientMap N.toSubgroup, ← Subgroup.comap_map_eq] at hi ⊢
  rw [map_derived]
  exact map_mem_derived (Profinite.quotientMap N.toSubgroup) (fun _ hy => Subgroup.mem_comap.1 (hi hy)) hx

theorem layer_exists_of_iInf (hU : ∀ i, IsClosed (U i : Set E)) (hd : Directed (· ≥ ·) U)
    (hW : ⨅ i, U i = W) (y : ∀ i, Layer (U i)) (hy : ∀ i j, U i ≤ U j → move (U i) (U j) 1 (y i) = y j) :
    ∃ v : Layer W, ∀ i, move W (U i) 1 v = y i := by
  let s (i : ι) : Set E := Subtype.val '' (Layer.mk (U i) ⁻¹' {y i})
  have hs (i : ι) : IsClosed (s i) :=
    (hU i).isClosedMap_subtype_val _ (isClosed_singleton.preimage (map_continuous (Layer.mk (U i))))
  have hle {i j : ι} (h : U i ≤ U j) : s i ⊆ s j := by
    rintro _ ⟨x, hx : _ = y i, rfl⟩
    exact ⟨⟨x, h x.2⟩, by rw [← hy i j h, ← hx, move_one h]; rfl, rfl⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
    (fun i j => (hd i j).imp fun _ h => ⟨hle h.1, hle h.2⟩)
    (fun i => .image _ (Layer.mk_surjective _ (y i))) (fun i => (hs i).isCompact) hs
  choose z hz hzx using Set.mem_iInter.1 hx
  refine ⟨Layer.mk W ⟨x, hW ▸ Subgroup.mem_iInf.2 fun i => hzx i ▸ (z i).2⟩, fun i => ?_⟩
  rw [move_one (hW ▸ iInf_le U i), Layer.inclusion_mk]
  exact (congrArg _ (Subtype.ext (hzx i).symm)).trans (hz i)

omit [Nonempty ι] in
theorem compactSpace_of_iInf (hU : ∀ i, IsClosed (U i : Set E)) (hW : ⨅ i, U i = W) : CompactSpace W :=
  Profinite.compactSpace_of_isClosed (by rw [← hW, Subgroup.coe_iInf]; exact isClosed_iInter hU)

theorem ext_of_iInf (hU : ∀ i, IsClosed (U i : Set E)) (hd : Directed (· ≥ ·) U) (hW : ⨅ i, U i = W)
    {a b : Iwasawa p (Layer W)} (h : ∀ i, push p W (U i) 1 a = push p W (U i) 1 b) : a = b := by
  have := compactSpace_of_iInf hU hW
  have (i : ι) := Profinite.compactSpace_of_isClosed (hU i)
  have hle {i j : ι} (h : U i ≤ U j) (v : Layer W) (hv : move W (U i) 1 v = 1) : move W (U j) 1 v = 1 := by
    rw [← mul_one (1 : E), ← move_move (.of_le h) (.of_le (hW ▸ iInf_le U i)), hv, map_one]
  exact Iwasawa.ext_of_map (fun i => move W (U i) 1)
    (fun i j => (hd i j).imp fun _ h => ⟨hle h.1, hle h.2⟩) (fun _ => layer_eq_one_of_iInf hU hd hW) h

theorem exists_of_iInf (hU : ∀ i, IsClosed (U i : Set E)) (hd : Directed (· ≥ ·) U) (hW : ⨅ i, U i = W)
    (a : ∀ i, Iwasawa p (Layer (U i))) (ha : ∀ i j, U i ≤ U j → push p (U i) (U j) 1 (a i) = a j) :
    ∃ b : Iwasawa p (Layer W), ∀ i, push p W (U i) 1 b = a i := by
  have := compactSpace_of_iInf hU hW
  have (i : ι) := Profinite.compactSpace_of_isClosed (hU i)
  let : Preorder ι := .lift (OrderDual.toDual ∘ U)
  have : IsDirectedOrder ι := ⟨hd⟩
  refine Iwasawa.exists_map_eq (fun i => move W (U i) 1) (fun i j _ => move (U j) (U i) 1)
    (fun i j (h : U j ≤ U i) v => ?_) (fun i j l (h : U j ≤ U i) (h' : U l ≤ U j) v => ?_)
    (fun y hy => layer_exists_of_iInf hU hd hW y fun i j => hy j i) a fun i j => ha j i
  · rw [move_move (.of_le h) (.of_le (hW ▸ iInf_le U j)), mul_one]
  · rw [move_move (.of_le h) (.of_le h'), mul_one]

end MainClauses.AnabelianReciprocity.Tower.Action
