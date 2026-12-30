import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence

open Complex
open scoped Classical

namespace GeneralLinearForms.GodementJacquet.ParameterSeparation

lemma cnt {ι : Type} [Fintype ι] (f : ι → ℂ) (M : ι → Multiset ℂ) (τ : ι) (a : ℂ)
    (hk : ∀ σ, σ ≠ τ → ∀ b ∈ M σ, b + f σ ≠ a + f τ) :
    Multiset.count (a + f τ) (∑ σ, (M σ).map (· + f σ)) = Multiset.count a (M τ) := by
  rw [Multiset.count_sum', Finset.sum_eq_single τ]
  · exact Multiset.count_map_eq_count' _ _ (add_left_injective _) _
  · intro σ _ hσ
    rw [Multiset.count_eq_zero]
    intro hm
    obtain ⟨b, hb, hbe⟩ := Multiset.mem_map.1 hm
    exact hk σ hσ b hb hbe
  · intro h; exact absurd (Finset.mem_univ τ) h

theorem main : ImaginaryShiftsSeparateMultisets := by
  intro ι _ t A B ht h
  let S : Finset ℂ := Finset.univ.biUnion (fun τ => (A τ).toFinset ∪ (B τ).toFinset)
  have hSA : ∀ σ, ∀ b ∈ A σ, b ∈ S := fun σ b hb =>
    Finset.mem_biUnion.2 ⟨σ, Finset.mem_univ _, by simp [hb]⟩
  have hSB : ∀ σ, ∀ b ∈ B σ, b ∈ S := fun σ b hb =>
    Finset.mem_biUnion.2 ⟨σ, Finset.mem_univ _, by simp [hb]⟩
  let F : Finset ℝ := ((Finset.univ ×ˢ Finset.univ) ×ˢ (S ×ˢ S)).image
    (fun p : (ι × ι) × (ℂ × ℂ) => (p.2.2.im - p.2.1.im) / (t p.1.1 - t p.1.2))
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset
    (F.preimage ((↑) : ℕ → ℝ) (Nat.cast_injective.injOn))
  let f : ι → ℂ := fun σ => I * ((((N : ℝ) * t σ : ℝ)) : ℂ)
  have key : ∀ τ σ : ι, σ ≠ τ → ∀ a ∈ S, ∀ b ∈ S, b + f σ ≠ a + f τ := by
    intro τ σ hne a ha b hb heq
    apply hN
    rw [Finset.mem_preimage, Finset.mem_image]
    refine ⟨((τ, σ), (a, b)), by simp [ha, hb], ?_⟩
    have him := congrArg Complex.im heq
    simp [f] at him
    have hd : t τ - t σ ≠ 0 := sub_ne_zero.mpr (ht.ne (Ne.symm hne))
    rw [div_eq_iff hd]
    linear_combination him
  funext τ
  ext a
  by_cases ha : a ∈ S
  · have e1 := cnt f A τ a (fun σ hσ b hb => key τ σ hσ a ha b (hSA σ b hb))
    have e2 := cnt f B τ a (fun σ hσ b hb => key τ σ hσ a ha b (hSB σ b hb))
    rw [← e1, ← e2]
    exact congrArg (Multiset.count _) (h N)
  · have hA : a ∉ A τ := fun h' => ha (hSA τ a h')
    have hB : a ∉ B τ := fun h' => ha (hSB τ a h')
    rw [Multiset.count_eq_zero.2 hA, Multiset.count_eq_zero.2 hB]

end GeneralLinearForms.GodementJacquet.ParameterSeparation
