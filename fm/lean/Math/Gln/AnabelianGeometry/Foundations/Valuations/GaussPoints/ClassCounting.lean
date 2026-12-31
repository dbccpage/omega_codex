import Mathlib

namespace PadicSections
namespace G

open Classical in
theorem exists_partition_image_sum_card_sub_one_le {α β : Type} (cl : Finset (Finset α))
    (hd : (cl : Set (Finset α)).PairwiseDisjoint id) (S : Set α) (hS : ∀ K ∈ cl, ∀ u ∈ K, u ∈ S)
    (ψ : S → β) (hinj : Function.Injective ψ) :
    ∃ cl' : Finset (Finset β), (cl' : Set (Finset β)).PairwiseDisjoint id ∧
      (∀ K' ∈ cl', ∃ K ∈ cl, ∀ y ∈ K', ∃ u : S, (u : α) ∈ K ∧ y = ψ u) ∧
      ∑ K ∈ cl, ((K.card : ℤ) - 1) ≤ ∑ K' ∈ cl', ((K'.card : ℤ) - 1) := by
  let e : S ↪ β := ⟨ψ, hinj⟩
  let f : Finset α → Finset β := fun K => (K.subtype (· ∈ S)).map e
  have hmem : ∀ K y, y ∈ f K ↔ ∃ u : S, (u : α) ∈ K ∧ ψ u = y := by
    intro K y; simp [f, e, Finset.mem_map, Finset.mem_subtype]
  have hcard : ∀ K ∈ cl, (f K).card = K.card := by
    intro K hK
    simp only [f, Finset.card_map, Finset.card_subtype]
    rw [Finset.filter_true_of_mem (hS K hK)]
  have hdis : ∀ K₁ ∈ cl, ∀ K₂ ∈ cl, K₁ ≠ K₂ → Disjoint (f K₁) (f K₂) := by
    intro K₁ h₁ K₂ h₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨u, hu, rfl⟩ := (hmem _ _).1 hy1
    obtain ⟨u', hu', he⟩ := (hmem _ _).1 hy2
    have := hinj he; subst this
    exact Finset.disjoint_left.1 (hd h₁ h₂ hne) hu hu'
  let cl₀ := cl.filter (fun K => K.Nonempty)
  refine ⟨cl₀.image f, ?_, ?_, ?_⟩
  · intro A hA B hB hAB
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hB
    obtain ⟨K₁, h₁, rfl⟩ := hA
    obtain ⟨K₂, h₂, rfl⟩ := hB
    have hne : K₁ ≠ K₂ := fun h => hAB (by rw [h])
    exact hdis K₁ (Finset.mem_filter.1 h₁).1 K₂ (Finset.mem_filter.1 h₂).1 hne
  · intro K' hK'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hK'
    refine ⟨K, (Finset.mem_filter.1 hK).1, fun y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := (hmem _ _).1 hy
    exact ⟨u, hu, rfl⟩
  · have hinjOn : Set.InjOn f cl₀ := by
      intro K₁ h₁ K₂ h₂ he
      by_contra hne
      have h₁' := Finset.mem_filter.1 h₁
      have h₂' := Finset.mem_filter.1 h₂
      obtain ⟨u, hu⟩ := h₁'.2
      have hy : ψ ⟨u, hS _ h₁'.1 u hu⟩ ∈ f K₁ := (hmem _ _).2 ⟨_, hu, rfl⟩
      have hdj := hdis K₁ h₁'.1 K₂ h₂'.1 hne
      rw [he] at hy
      exact Finset.disjoint_left.1 hdj ((hmem _ _).2 ⟨_, hu, rfl⟩) hy
    rw [Finset.sum_image hinjOn]
    rw [← Finset.sum_filter_add_sum_filter_not cl (fun K => K.Nonempty)]
    have h1 : ∑ K ∈ cl.filter (fun K => ¬ K.Nonempty), ((K.card : ℤ) - 1) ≤ 0 := by
      apply Finset.sum_nonpos
      intro K hK
      rw [Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hK).2]; simp
    have h2 : ∑ K ∈ cl₀, (((f K).card : ℤ) - 1) = ∑ K ∈ cl₀, ((K.card : ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro K hK; rw [hcard K (Finset.mem_filter.1 hK).1]
    rw [h2]; linarith

end G
end PadicSections
