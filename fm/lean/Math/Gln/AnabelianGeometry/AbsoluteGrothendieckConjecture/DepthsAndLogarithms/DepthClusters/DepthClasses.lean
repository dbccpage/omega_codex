import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements

namespace AbsoluteGrothendieck.ConfigurationProductFibres.TA

variable {m : ℕ}

noncomputable def depthClass (h : Fin m → Fin m → ℝ) (τ : ℝ) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => i = j ∨ τ ≤ h i j)

theorem mem_depthClass {h : Fin m → Fin m → ℝ} {τ : ℝ} {i j : Fin m} :
    j ∈ depthClass h τ i ↔ (i = j ∨ τ ≤ h i j) := by simp [depthClass]

theorem eq_or_le_depth_trans {h : Fin m → Fin m → ℝ} (hd : Depth h) {τ : ℝ} {i j k : Fin m}
    (h1 : i = j ∨ τ ≤ h i j) (h2 : j = k ∨ τ ≤ h j k) : i = k ∨ τ ≤ h i k := by
  by_cases hij : i = j
  · subst hij; exact h2
  by_cases hjk : j = k
  · subst hjk; exact h1
  by_cases hik : i = k
  · exact Or.inl hik
  rcases h1 with h1 | h1
  · exact absurd h1 hij
  rcases h2 with h2 | h2
  · exact absurd h2 hjk
  exact Or.inr (le_trans (le_min h1 h2) (hd.2.2.2 i j k hij hjk hik))

theorem eq_or_le_depth_symm {h : Fin m → Fin m → ℝ} (hd : Depth h) {τ : ℝ} {i j : Fin m}
    (h1 : i = j ∨ τ ≤ h i j) : j = i ∨ τ ≤ h j i := by
  rcases h1 with h1 | h1
  · exact Or.inl h1.symm
  · right; rw [hd.1 j i]; exact h1

theorem eq_or_le_depth_of_mem_depthClass {h : Fin m → Fin m → ℝ} (hd : Depth h) {τ : ℝ} {i j l : Fin m}
    (hj : j ∈ depthClass h τ i) (hl : l ∈ depthClass h τ i) : j = l ∨ τ ≤ h j l :=
  eq_or_le_depth_trans hd (eq_or_le_depth_symm hd (mem_depthClass.1 hj)) (mem_depthClass.1 hl)

theorem depthClass_disjoint_or_subset {h : Fin m → Fin m → ℝ} (hd : Depth h) {τ τ' : ℝ} (hle : τ ≤ τ') (i i' : Fin m) :
    Disjoint (depthClass h τ i) (depthClass h τ' i') ∨ depthClass h τ' i' ⊆ depthClass h τ i := by
  by_cases hdis : Disjoint (depthClass h τ i) (depthClass h τ' i')
  · exact Or.inl hdis
  right
  obtain ⟨l, hl1, hl2⟩ := Finset.not_disjoint_iff.1 hdis
  intro x hx
  have h1 : l = x ∨ τ ≤ h l x := (eq_or_le_depth_of_mem_depthClass hd hl2 hx).imp_right (le_trans hle)
  exact mem_depthClass.2 (eq_or_le_depth_trans hd (mem_depthClass.1 hl1) h1)

theorem depthClass_ne_univ {h : Fin m → Fin m → ℝ} (hd : Depth h) {τ : ℝ} (hτ : 0 < τ) (i : Fin m) :
    depthClass h τ i ≠ Finset.univ := by
  intro hu
  obtain ⟨p, q, hpq, h0⟩ := hd.2.2.1
  have hp : p ∈ depthClass h τ i := by rw [hu]; exact Finset.mem_univ p
  have hq : q ∈ depthClass h τ i := by rw [hu]; exact Finset.mem_univ q
  rcases eq_or_le_depth_of_mem_depthClass hd hp hq with h1 | h1
  · exact hpq h1
  · linarith

theorem pair_mem_depthClass_iff {h : Fin m → Fin m → ℝ} (hd : Depth h) {τ : ℝ} {i j : Fin m} (hij : i ≠ j)
    (F : Finset (Fin m)) :
    ((2 ≤ F.card ∧ ∃ k, F = depthClass h τ k) ∧ i ∈ F ∧ j ∈ F) ↔ (F = depthClass h τ i ∧ τ ≤ h i j) := by
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hi, hj⟩
    refine ⟨?_, ?_⟩
    · ext l
      rw [mem_depthClass, mem_depthClass]
      constructor
      · intro hl; exact eq_or_le_depth_trans hd (eq_or_le_depth_symm hd (mem_depthClass.1 hi)) hl
      · intro hl; exact eq_or_le_depth_trans hd (mem_depthClass.1 hi) hl
    · exact (eq_or_le_depth_of_mem_depthClass hd hi hj).resolve_left hij
  · rintro ⟨rfl, hr⟩
    have hi : i ∈ depthClass h τ i := mem_depthClass.2 (Or.inl rfl)
    have hj : j ∈ depthClass h τ i := mem_depthClass.2 (Or.inr hr)
    exact ⟨⟨Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩, i, rfl⟩, hi, hj⟩

end AbsoluteGrothendieck.ConfigurationProductFibres.TA
