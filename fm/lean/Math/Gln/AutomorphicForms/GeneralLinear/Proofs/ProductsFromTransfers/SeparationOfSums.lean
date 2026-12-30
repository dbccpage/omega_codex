import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SeparatingByShifts

namespace GeneralLinearForms.Proofs₂.SeparationOfSums
open scoped Classical

theorem cnt {ι : Type} [Fintype ι] (σ : ι → ℂ) (A : ι → Multiset ℂ) (N : ℕ) (t : ι) (z : ℂ)
    (h : ∀ τ, τ ≠ t → z + (N : ℂ) * (σ t - σ τ) ∉ A τ) :
    Multiset.count (z + (N : ℂ) * σ t) (∑ τ, (A τ).map (· + (N : ℂ) * σ τ)) = Multiset.count z (A t) := by
  rw [Multiset.count_sum']
  have key : ∀ τ, Multiset.count (z + (N : ℂ) * σ t) ((A τ).map (· + (N : ℂ) * σ τ))
      = Multiset.count (z + (N : ℂ) * (σ t - σ τ)) (A τ) := by
    intro τ
    have e : z + (N : ℂ) * σ t = (fun x : ℂ => x + (N : ℂ) * σ τ) (z + (N : ℂ) * (σ t - σ τ)) := by
      simp only []; ring
    rw [e]
    exact Multiset.count_map_eq_count' _ _ (add_left_injective _) _
  rw [Finset.sum_eq_single t]
  · rw [key]; simp
  · intro τ _ hτ
    rw [key]; exact Multiset.count_eq_zero_of_notMem (h τ hτ)
  · intro h'; exact absurd (Finset.mem_univ t) h'

theorem main : GeneralLinearForms.ProductsFromTransfers.MultisetSeparationByShifts := by
  intro ι _ σ A B hσ h
  funext t
  ext z
  have fin : (⋃ τ : {τ : ι // τ ≠ t}, {N : ℕ | z + (N : ℂ) * (σ t - σ τ.1) ∈ A τ.1 + B τ.1}).Finite := by
    refine Set.finite_iUnion fun τ => ?_
    have hd : σ t - σ τ.1 ≠ 0 := sub_ne_zero.2 fun e => τ.2 (hσ e).symm
    have : {N : ℕ | z + (N : ℂ) * (σ t - σ τ.1) ∈ A τ.1 + B τ.1}
        = (fun N : ℕ => z + (N : ℂ) * (σ t - σ τ.1)) ⁻¹' ((A τ.1 + B τ.1).toFinset : Set ℂ) := by
      ext N; simp
    rw [this]
    refine Set.Finite.preimage ?_ (Finset.finite_toSet _)
    intro a _ b _ hab
    have h1 : (a : ℂ) * (σ t - σ τ.1) = (b : ℂ) * (σ t - σ τ.1) := add_left_cancel hab
    exact_mod_cast mul_right_cancel₀ hd h1
  obtain ⟨N, hN⟩ := fin.exists_notMem
  have hN' : ∀ τ, τ ≠ t → z + (N : ℂ) * (σ t - σ τ) ∉ A τ + B τ := by
    intro τ hτ hm
    exact hN (Set.mem_iUnion.2 ⟨⟨τ, hτ⟩, hm⟩)
  rw [← cnt σ A N t z (fun τ hτ hm => hN' τ hτ (Multiset.mem_add.2 (Or.inl hm))),
    ← cnt σ B N t z (fun τ hτ hm => hN' τ hτ (Multiset.mem_add.2 (Or.inr hm))), h N]

end GeneralLinearForms.Proofs₂.SeparationOfSums
