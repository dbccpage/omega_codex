import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MarkedGraphOfGroups

theorem sum_flags_at_vertex_eq_sum_ite₂ {k n : ℕ} (S : NodalGraphShape k n) {A : Type} [AddCommGroup A] (f : GraphFlag k n → A) (v : Fin (S.r + 1)) :
    ∑ j : Fin (S.nv v), f (S.ev v j).1 = ∑ b : GraphFlag k n, if S.vx b = v then f b else 0 := by
  classical
  rw [Equiv.sum_comp (S.ev v) (fun b => f b.1), ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem exists_flow_with_boundary_along_path {k n : ℕ} (S : NodalGraphShape k n) (hS : S.IsStableConnectedWithLeg) {A : Type} [AddCommGroup A] (a : A) (w : Fin (S.r + 1)) :
    ∃ f : GraphFlag k n → A, (∀ v, (∑ b : GraphFlag k n, if S.vx b = v then f b else 0) =
      (if w = v then a else 0) - if 0 = v then a else 0) ∧
      (∀ e, f (Sum.inl (e, false)) + f (Sum.inl (e, true)) = 0) ∧ ∀ j, f (Sum.inr j) = 0 := by
  classical
  have key : ∀ (e : Fin k) (c d : Bool), c ≠ d → ∀ f : GraphFlag k n → A,
      ((∀ v, (∑ b : GraphFlag k n, if S.vx b = v then f b else 0) =
        (if S.vx (Sum.inl (e, c)) = v then a else 0) - if 0 = v then a else 0) ∧
      (∀ e, f (Sum.inl (e, false)) + f (Sum.inl (e, true)) = 0) ∧ ∀ j, f (Sum.inr j) = 0) →
      ∃ f : GraphFlag k n → A, (∀ v, (∑ b : GraphFlag k n, if S.vx b = v then f b else 0) =
        (if S.vx (Sum.inl (e, d)) = v then a else 0) - if 0 = v then a else 0) ∧
      (∀ e, f (Sum.inl (e, false)) + f (Sum.inl (e, true)) = 0) ∧ ∀ j, f (Sum.inr j) = 0 := by
    rintro e c d hcd f ⟨h1, h2, h3⟩
    refine ⟨fun b => f b + ((if b = Sum.inl (e, d) then a else 0) - if b = Sum.inl (e, c) then a else 0),
      fun v => ?_, fun e' => ?_, fun j => by simp [h3]⟩
    · have : ∀ b : GraphFlag k n, (if S.vx b = v then f b + ((if b = Sum.inl (e, d) then a else 0) -
          if b = Sum.inl (e, c) then a else 0) else 0) = (if S.vx b = v then f b else 0) +
          ((if b = Sum.inl (e, d) then (if S.vx b = v then a else 0) else 0) -
          if b = Sum.inl (e, c) then (if S.vx b = v then a else 0) else 0) := fun b => by
        split_ifs <;> simp
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, h1]
      abel
    · rw [add_add_add_comm, h2]
      by_cases he : e' = e
      · subst he
        cases c <;> cases d <;> simp at hcd ⊢
      · simp [he]
  exact hS.2.2 {w | ∃ f : GraphFlag k n → A, (∀ v, (∑ b : GraphFlag k n, if S.vx b = v then f b else 0) =
      (if w = v then a else 0) - if 0 = v then a else 0) ∧
      (∀ e, f (Sum.inl (e, false)) + f (Sum.inl (e, true)) = 0) ∧ ∀ j, f (Sum.inr j) = 0} ⟨0, by simp⟩
    (fun e => ⟨fun ⟨f, hf⟩ => key e false true (by simp) f hf, fun ⟨f, hf⟩ => key e true false (by simp) f hf⟩) w

theorem graph_flows_on_connected_graph : Flow_Cut := by
  classical
  intro k n S A _ a c l hS h
  let f0 : GraphFlag k n → A := fun b => match b with
    | Sum.inl (e, true) => c e
    | Sum.inl (_, false) => 0
    | Sum.inr j => l j
  let a0 : Fin (S.r + 1) → A := fun v => a v - ∑ b : GraphFlag k n, if S.vx b = v then f0 b else 0
  have h0 : ∑ v, a0 v = 0 := by
    simp only [a0, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, h]
    simp [f0, Fintype.sum_sum_type, Fintype.sum_prod_type]
  choose f h1 h2 h3 using fun w => exists_flow_with_boundary_along_path S hS (a0 w) w
  refine ⟨fun b => f0 b + ∑ w, f w b, fun v => ?_, fun e => ?_, fun j => by simp [f0, h3]⟩
  · rw [sum_flags_at_vertex_eq_sum_ite₂ S (fun b => f0 b + ∑ w, f w b)]
    have : ∀ b : GraphFlag k n, (if S.vx b = v then f0 b + ∑ w, f w b else 0) =
        (if S.vx b = v then f0 b else 0) + ∑ w, if S.vx b = v then f w b else 0 := fun b => by
      split_ifs <;> simp
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : (∑ w, if 0 = v then a0 w else 0) = 0 := by split_ifs <;> simp [h0]
    rw [this]
    simp [a0]
  · rw [add_add_add_comm, ← Finset.sum_add_distrib]
    simp [f0, h2]

end AbsoluteGrothendieck.NodalDataConverse
