import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeEigenformChoice
open GeneralLinearForms.ClassicalHecke

lemma aux {V A ι : Type} [AddCommGroup V] [Module ℂ V] (T : ι → V →ₗ[ℂ] V) (y : A → V) (μ : A → ι → ℂ)
    (hT : ∀ a i, T i (y a) = μ a i • y a) (t : Finset V) :
    (↑t : Set V) ⊆ Set.range y → ∀ x ∈ Submodule.span ℂ (↑t : Set V), x ≠ 0 →
      ∃ a, y a ≠ 0 ∧ ∀ i c, T i x = c • x → c = μ a i := by
  induction t using Finset.induction_on with
  | empty =>
    intro _ x hx hx0
    simp at hx
    exact absurd hx hx0
  | insert v t _ ih =>
    intro hsub x hx hx0
    rw [Finset.coe_insert] at hsub hx
    have hsub' : (↑t : Set V) ⊆ Set.range y := fun w hw => hsub (Set.mem_insert_of_mem _ hw)
    obtain ⟨a, rfl⟩ := hsub (Set.mem_insert _ _)
    obtain ⟨r, w, hw, rfl⟩ := Submodule.mem_span_insert.1 hx
    by_cases hg : y a ≠ 0 ∧ ∀ i c, T i (r • y a + w) = c • (r • y a + w) → c = μ a i
    · exact ⟨a, hg⟩
    by_cases hy : y a = 0
    · rw [hy, smul_zero, zero_add] at hx0 ⊢
      exact ih hsub' w hw hx0
    have hg' : ∃ i c, T i (r • y a + w) = c • (r • y a + w) ∧ c ≠ μ a i := by
      by_contra hn
      push Not at hn
      exact hg ⟨hy, hn⟩
    obtain ⟨i, c, hc, hne⟩ := hg'
    have hinv : T i w ∈ Submodule.span ℂ (↑t : Set V) := by
      have : Submodule.map (T i) (Submodule.span ℂ (↑t : Set V)) ≤ Submodule.span ℂ (↑t : Set V) := by
        rw [Submodule.map_span_le]
        intro m hm
        obtain ⟨b, rfl⟩ := hsub' hm
        rw [hT]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hm)
      exact this (Submodule.mem_map_of_mem hw)
    have hx' : (c - μ a i) • (r • y a + w) = T i w - μ a i • w := by
      rw [sub_smul, ← hc, map_add, map_smul, hT, smul_add, smul_comm r]
      abel
    have hmem : (c - μ a i) • (r • y a + w) ∈ Submodule.span ℂ (↑t : Set V) := by
      rw [hx']; exact Submodule.sub_mem _ hinv (Submodule.smul_mem _ _ hw)
    have hne' : (c - μ a i) • (r • y a + w) ≠ 0 := smul_ne_zero (sub_ne_zero.2 hne) hx0
    obtain ⟨b, hb, hgb⟩ := ih hsub' _ hmem hne'
    refine ⟨b, hb, fun j c' hj => hgb j c' ?_⟩
    rw [map_smul, hj, smul_comm]

theorem main : St_pick := by
  intro V A ι _ _ T y μ hT x hx hx0
  obtain ⟨t, ht, hxt⟩ := Submodule.mem_span_finite_of_mem_span hx
  exact aux T y μ hT t ht x hxt hx0

end GeneralLinearForms.Proofs₂.HeckeEigenformChoice
