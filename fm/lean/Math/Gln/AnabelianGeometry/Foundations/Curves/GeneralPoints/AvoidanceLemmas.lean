import Mathlib

namespace PadicSections.G.GreedyPointAvoidance

open Classical in
theorem greedy {α : Type} (G : Set α) (hG : G.Infinite) (Bd : Finset α → Set α)
    (hB : ∀ s, (Bd s).Finite) : ∃ Q : ℕ → α, Function.Injective Q ∧
      ∀ j, Q j ∈ G ∧ Q j ∉ Bd ((Finset.range j).image Q) := by
  classical
  have hex : ∀ s : Finset α, ∃ x, x ∈ G ∧ x ∉ Bd s ∧ x ∉ s := fun s => by
    obtain ⟨x, hx, hx'⟩ := (hG.sdiff ((hB s).union s.finite_toSet)).nonempty
    exact ⟨x, hx, fun h => hx' (Or.inl h), fun h => hx' (Or.inr h)⟩
  choose pick hpick using hex
  let pre : ℕ → Finset α := fun n => Nat.rec ∅ (fun _ s => insert (pick s) s) n
  have hpre : ∀ n, pre n = (Finset.range n).image (fun n => pick (pre n)) := by
    intro n
    induction n with
    | zero => simp [pre]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.image_insert, ← ih]
  refine ⟨fun n => pick (pre n), ?_, fun j => ?_⟩
  · intro i j h
    have h' : pick (pre i) = pick (pre j) := h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : pick (pre i) ∈ pre j := by
        rw [hpre j]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hlt)
      rw [h'] at this; exact (hpick (pre j)).2.2 this
    · have : pick (pre j) ∈ pre i := by
        rw [hpre i]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hlt)
      rw [← h'] at this; exact (hpick (pre i)).2.2 this
  · show pick (pre j) ∈ G ∧ pick (pre j) ∉ Bd ((Finset.range j).image fun n => pick (pre n))
    rw [← hpre]
    exact ⟨(hpick _).1, (hpick _).2.1⟩

theorem mem_of_alg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    [IsAlgClosed L] (x : Ω) (hx : IsAlgebraic L x) : x ∈ L := by
  have hi := hx.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hi)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one L x h1
  rw [← hy]
  exact y.2

end PadicSections.G.GreedyPointAvoidance
