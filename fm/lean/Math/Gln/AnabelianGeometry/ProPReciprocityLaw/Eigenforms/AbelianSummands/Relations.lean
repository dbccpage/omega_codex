import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Finset ProP.Count Relations

theorem exists_edgesHaveDegree {g r n k : ℕ} {Ω : Mat g ℂ} {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ} {V : Type}
    [Finite V] (R : V → Summand Ω r) (i : V → Fin (n + 1)) {centre : V → V} {Z : Mat r ℂ} {w : Fin k → V} {o : V}
    (hr : 2 ≤ r) (same : ∀ v, R (centre v) = R v) (hf : AreFrames ∅ Ω τ n f) (inj : Function.Injective w)
    (star : ∀ x, centre (w x) = o) (hZ : ∀ c : ℂ, Z ≠ c • 1) (keeps : ∀ x, (R (w x)).Keeps (f (i (w x))) Z)
    (proper : ∀ x, ∃ X, ¬(R (w x)).Keeps (f (i (w x))) X) :
    ∃ t, EdgesHaveDegree R (fun v => f (i v)) centre t ∧
      t + k ≤ Nat.card {v // centre v ≠ v} * (r ^ 2 - 1) + 2 * r ^ 2 + 1 := by
  classical
  have := Fintype.ofFinite V
  choose m model using fun y => exists_isModel hf (i y).is_le (R y)
  replace model (y) (T : Finset ℂ) := (model y).mono (hull_mono (Set.empty_subset T))
  obtain ⟨T₀, card₀, defined⟩ := exists_isOver univ ![Z, m o]
  let E : Finset V := {y | centre y ≠ y}
  let W := univ.image w
  obtain ⟨T₁, -, card₁, bound⟩ := exists_isProjOver_family (t := r ^ 2 - 2)
      (A := fun y => m y * (m (centre y))⁻¹) T₀ (E ∩ W) fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_inter.1 hy).2
    obtain ⟨T, card, hT⟩ := (model (w x) T₀).exists_parameters (proper x) (defined 0 (mem_univ _)) (keeps x) hZ
    rw [star]
    exact ⟨T, by omega, hT.mul ((defined 1 (mem_univ _)).inv.mono (hull_mono Set.subset_union_left)).isProjOver⟩
  obtain ⟨T₂, le, card₂, free⟩ := exists_isProjOver_family T₁ (E \ W) fun y _ =>
    (exists_isProjOver (m y * (m (centre y))⁻¹)).imp fun _ h => ⟨h.1, h.2.mono (hull_mono Set.subset_union_right)⟩
  refine ⟨#T₂, ⟨T₂, le_rfl, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨z, hz, defined⟩ := (model y T₂).isProjOver_edge (same y ▸ model (centre y) T₂) <| by
      by_cases h : y ∈ W
      · exact (bound y (by simp [E, hy, h])).mono le
      · exact free y (by simp [E, hy, h])
    exact ⟨z, hz, fun a b => mem_hull.1 (defined a b)⟩
  have one : #(W \ E) ≤ 1 := by
    simp only [card_le_one, mem_sdiff, W, E, mem_image, mem_filter, mem_univ, true_and, not_not]
    rintro _ ⟨⟨x, rfl⟩, hx⟩ _ ⟨⟨y, rfl⟩, hy⟩
    rw [← hx, ← hy, star, star]
  have vertices : #(W \ E) + #(E ∩ W) = k := by
    rw [inter_comm, card_sdiff_add_card_inter, card_image_of_injective _ inj, card_fin]
  have edges : Nat.card {y // centre y ≠ y} = #(E \ W) + #(E ∩ W) := by
    rw [card_sdiff_add_card_inter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have four := Nat.pow_le_pow_left hr 2
  replace card₀ : #T₀ ≤ 2 * r ^ 2 := card₀
  rw [show r ^ 2 - 1 = r ^ 2 - 2 + 1 by omega] at card₂ ⊢
  rw [edges]
  linarith

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
