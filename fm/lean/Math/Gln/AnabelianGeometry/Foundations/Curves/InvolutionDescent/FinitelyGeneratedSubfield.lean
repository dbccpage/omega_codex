import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

namespace FiniteGenerationOfIntegral

theorem fg_of_integral {k Z : Type} [Field k] [Field Z] [Algebra k Z] (hfg : (⊤ : IntermediateField k Z).FG)
    (L : IntermediateField k Z) (hint : ∀ a : Z, IsIntegral L a) : L.FG := by
  obtain ⟨s, hs⟩ := hfg
  choose p hpm hpa using hint
  let C : Finset Z := s.biUnion (fun a => (p a).support.image (fun i => (((p a).coeff i : L) : Z)))
  let L₀ := IntermediateField.adjoin k (C : Set Z)
  have hCL : ∀ c ∈ C, c ∈ L := by
    intro c hc
    simp only [C, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨a, -, i, -, rfl⟩ := hc
    exact ((p a).coeff i).2
  have hL₀L : L₀ ≤ L := IntermediateField.adjoin_le_iff.2 (fun c hc => hCL c hc)
  have hint₀ : ∀ a ∈ s, IsIntegral L₀ a := by
    intro a ha
    have hlift : p a ∈ Polynomial.lifts (IntermediateField.inclusion hL₀L).toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      by_cases hn : (p a).coeff n = 0
      · exact ⟨0, by rw [hn, map_zero]⟩
      · have hmem : (((p a).coeff n : L) : Z) ∈ C := by
          simp only [C, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨a, ha, n, Polynomial.mem_support_iff.2 hn, rfl⟩
        exact ⟨⟨_, IntermediateField.subset_adjoin k _ hmem⟩, Subtype.ext rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hpm a)
    refine ⟨q, hqm, ?_⟩
    have h1 := hpa a
    rw [← hq, Polynomial.eval₂_map] at h1
    exact h1
  have hfd : FiniteDimensional L₀ (IntermediateField.adjoin L₀ (s : Set Z)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => hint₀ x hx)
  have htop : IntermediateField.adjoin L₀ (s : Set Z) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k)]
    rw [eq_top_iff, ← hs]
    exact IntermediateField.adjoin_le_iff.2 (fun x hx => IntermediateField.subset_adjoin L₀ _ hx)
  rw [htop] at hfd
  have hfd' : FiniteDimensional L₀ Z :=
    (IntermediateField.topEquiv (F := L₀) (E := Z)).toLinearEquiv.finiteDimensional
  obtain ⟨t, ht⟩ := IntermediateField.fg_of_noetherian (IntermediateField.extendScalars hL₀L)
  refine ⟨C ∪ t, ?_⟩
  have h2 := congrArg (IntermediateField.restrictScalars k) ht
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.extendScalars_restrictScalars] at h2
  rw [← h2, Finset.coe_union, IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  congr 1
  exact (IntermediateField.adjoin_self k L₀).symm

end FiniteGenerationOfIntegral

end PadicSections.G.Mv
