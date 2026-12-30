import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.BoundarySplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.SingleWord

namespace AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
variable {G : Type} [Group G] {α : Type}

def nf_C (M : List (α × Bool)) (L : List (List (α × Bool))) : Prop :=
  ∀ J : Set (List (α × Bool)), (∃ u ∈ L, u ∈ J) →
    ∃ u ∈ L, u ∈ J ∧ ∃ x ∈ u, nf_i x ∈ M ∨ ∃ u' ∈ L, u' ∉ J ∧ nf_i x ∈ u'

theorem nf_C_step {A1 A2 B1 B2 : List (α × Bool)} {x : α × Bool} {L1 L2 : List (List (α × Bool))}
    (hC : nf_C (A1 ++ x :: A2) (L1 ++ (B1 ++ nf_i x :: B2) :: L2))
    (hn : ∀ u ∈ L1 ++ L2, x ∉ u ∧ nf_i x ∉ u) : nf_C (A2 ++ A1 ++ B2 ++ B1) (L1 ++ L2) := by
  rintro J ⟨u, hu, hJ⟩
  have hm : ∀ v : List (α × Bool), v ∈ L1 ++ (B1 ++ nf_i x :: B2) :: L2 ↔
      v = B1 ++ nf_i x :: B2 ∨ v ∈ L1 ++ L2 := fun v => by
    simp only [List.mem_append, List.mem_cons]
    tauto
  obtain ⟨v, hv, ⟨vJ, vn⟩, y, hy, h⟩ := hC (J \ {B1 ++ nf_i x :: B2})
    ⟨u, (hm u).2 (.inr hu), hJ, fun e1 => (hn u hu).2 (by rw [Set.mem_singleton_iff.1 e1]; simp)⟩
  have hv' := ((hm v).1 hv).resolve_left vn
  have n1 : nf_i y ≠ x := fun e1 => (hn v hv').2 (by rw [← e1, letterInverse_letterInverse]; exact hy)
  have n2 : nf_i y ≠ nf_i x := fun e1 => (hn v hv').1 (by rw [← letterInverse_letterInverse x, ← e1, letterInverse_letterInverse]; exact hy)
  refine ⟨v, hv', vJ, y, hy, ?_⟩
  rcases h with h | ⟨u', hu', uJ, h⟩
  · left
    simp only [List.mem_append, List.mem_cons] at h ⊢
    tauto
  · by_cases e1 : u' = B1 ++ nf_i x :: B2
    · left
      rw [e1] at h
      simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto
    · exact .inr ⟨u', ((hm u').1 hu').resolve_left e1, fun k => uJ ⟨k, e1⟩, h⟩

theorem nf_many (e : α → G) (n : ℕ) : ∀ (A : Finset α) (M : List (α × Bool)) (L : List (List (α × Bool))),
    L.length = n → nf_Q A (M ++ L.flatten) → nf_C M L →
    nf_N (Subgroup.closure (e '' (A : Set α))) A.card (ev e M :: L.map (ev e)) := by
  classical
  induction n with
  | zero =>
    intro A M L hl hQ _
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact nf_one e _ A M (Nat.lt_succ_self _) (by simpa using hQ)
  | succ n ih =>
    intro A M L hl hQ hC
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_length_pos (l := L) (by omega)
    obtain ⟨u, hu, -, y, hy, h⟩ := hC Set.univ ⟨u0, hu0, trivial⟩
    have h' : nf_i y ∈ M := h.resolve_right fun ⟨_, _, k, _⟩ => k trivial
    obtain ⟨x, rfl⟩ : ∃ x : α × Bool, y = nf_i x := ⟨nf_i y, (letterInverse_letterInverse y).symm⟩
    rw [letterInverse_letterInverse] at h'
    obtain ⟨A1, A2, rfl⟩ := List.append_of_mem h'
    obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hy
    obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hu
    obtain ⟨hx, hQ'⟩ := nf_Q_erase (x := x) (W' := A2 ++ A1 ++ B2 ++ B1 ++ (L1 ++ L2).flatten) hQ
      (List.perm_iff_count.2 fun t => by
        simp only [List.flatten_append, List.flatten_cons, List.count_append, List.count_cons]; omega)
    have hm := hQ'.2.2
    simp only [List.forall_mem_append] at hm
    obtain ⟨⟨⟨⟨m2, m1⟩, -⟩, m3⟩, m4⟩ := hm
    have k := ih _ _ _ (by simp at hl ⊢; omega) hQ' (nf_C_step hC fun v hv =>
      ⟨fun k => (Finset.mem_erase.1 (m4 _ (List.mem_flatten.2 ⟨v, hv, k⟩))).1 rfl,
        fun k => (Finset.mem_erase.1 (m4 _ (List.mem_flatten.2 ⟨v, hv, k⟩))).1 rfl⟩)
    simp only [nf_ev_app, List.map_append] at k
    have k2 := normalForm_succ_of_boundary_split k (nf_ev_mem e _ _ m1) (nf_ev_mem e _ _ m2) (nf_ev_mem e _ _ m3) (nf_le_erase e A x hx)
    rw [Finset.card_erase_add_one hx] at k2
    simpa only [nf_ev_app, nf_ev_cons, letterValue_letterInverse, mul_assoc, List.map_append, List.map_cons] using k2

end AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
