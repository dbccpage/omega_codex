import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section

theorem as_ev_filter {G : Type} [Group G] {α : Type} [DecidableEq α] (A : Finset α) (e : α → G)
    (h : ∀ a : α, a ∉ A → e a = 1) (l : List (α × Bool)) : ev e (l.filter fun a => a.1 ∈ A) = ev e l := by
  unfold ev
  rw [FreeGroup.lift_mk, FreeGroup.lift_mk]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 ∈ A
    · simp [List.filter_cons, ha, ih]
      all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
    · simp [List.filter_cons, ha, ih, h _ ha]
      all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))

theorem as_quad_filter {α : Type} [DecidableEq α] (A : Finset α) {s : ℕ} {w : Fin s → List (α × Bool)} (h : Quad w) :
    Quad fun j : Fin s => (w j).filter fun a => a.1 ∈ A := by
  refine ⟨?_, fun j a b hm => ?_⟩
  · have : (List.ofFn fun j : Fin s => (w j).filter fun a => a.1 ∈ A).flatten =
        (List.ofFn w).flatten.filter fun a => a.1 ∈ A := by
      rw [List.filter_flatten, List.map_ofFn]
      rfl
    rw [this]
    exact h.1.filter _
  · rw [List.mem_filter] at hm
    obtain ⟨j', hj⟩ := h.2 j a b hm.1
    exact ⟨j', List.mem_filter.2 ⟨hj, hm.2⟩⟩

theorem openSubgroupHasType_of_wordNormalForm (hN : QuadraticWordNormalForm) (hB : Bas_Cut) (hW : Word_Cut) (hS : Sch_Cut) (hL : Lift_Cut) (hC : Cnt_Cut)
    (hK : Con_Cut) (hZ : Zero_Cut) : OpenSubgroupHasType := by
  intro F _ _ _ _ _ _ g n α β x U n1 cb tb hn hP hU hl
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b0, -⟩ := hl 0 1
  obtain ⟨s1, rfl⟩ : ∃ s1, n1 = s1 + 1 := ⟨n1 - 1, by have := b0.pos; omega⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨v, v1, v2⟩ := hW g m
  obtain ⟨σ, pt, s, A, a1, a2, a3, a4, a5⟩ := hS F _ (bs α β x) U ((hB F g m α β x).1 hP).2 hU
  obtain ⟨w0, w1, w2⟩ := hL F _ (bs α β x) _ v x U _ σ pt s _ cb tb v1 (v2 F α β x hP.1) hU a1 a2 hl
  let w : Fin (s1 + 1) → List _ := fun j => (w0 j).filter fun a => a.1 ∈ A
  have q1 : Quad w := as_quad_filter A w1
  have q2 : IsConjCuspElements x U cb tb fun b => ev s (w b) := by
    simpa only [w, as_ev_filter A s a3] using w2
  obtain ⟨g1, r, a, b, y, z, c1, c2, c3, c4⟩ := hN U _ A s s1 w q1 (hK F g _ α β x U _ cb tb _ s w hP hU hl q1 q2)
    fun j a b h => by simpa using (List.mem_filter.1 h).2
  have q3 : IsConjCuspElements x U cb tb y := fun j => by
    obtain ⟨c, -, hc⟩ := c3 j
    obtain ⟨u, hu⟩ := q2 j
    refine ⟨c * u, ?_⟩
    rw [hc, Subgroup.coe_mul, Subgroup.coe_mul, hu]
    simp [mul_assoc]
  have q4 := hC U _ A s _ (Sum.elim (bs a b y) z) a5 (by simp; omega) c4.ge
  obtain rfl := hZ F g _ α β x U s1 cb tb g1 r a b y z hP hU hl q3 c2 q4
  refine ⟨g1, a, b, y, q3, (hB U g1 s1 a b y).2 ⟨c2, hC U _ A s _ (bs a b y) a5 (by simp; omega) ?_⟩, ?_⟩
  · rw [← c4, Set.Sum.elim_range]
    simp
  · simp only [Fintype.card_sum, Fintype.card_fin] at a4
    rw [← c1] at a4
    have a6 := congrArg (Nat.cast : ℕ → ℤ) a4
    push_cast at a6 ⊢
    linarith

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
