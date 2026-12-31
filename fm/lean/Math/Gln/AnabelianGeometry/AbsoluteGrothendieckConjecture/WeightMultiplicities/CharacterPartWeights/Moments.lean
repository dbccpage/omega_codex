import Mathlib

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1
open Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def lagrangeVanishingAtZero (K : Type) [Field K] (S : Finset ℤ) (k : ℤ) : K[X] :=
  C ((k : K) * ∏ s ∈ (S.erase k).erase 0, ((k : K) - (s : K)))⁻¹ *
    (X * ∏ s ∈ (S.erase k).erase 0, (X - C (s : K)))

theorem lagrangeVanishingAtZero_coeff (S : Finset ℤ) (k : ℤ) : (lagrangeVanishingAtZero K S k).coeff 0 = 0 := by
  simp [lagrangeVanishingAtZero, mul_coeff_zero]

theorem lagrangeVanishingAtZero_self (S : Finset ℤ) (k : ℤ) (hk : k ≠ 0) : (lagrangeVanishingAtZero K S k).eval (k : K) = 1 := by
  simp only [lagrangeVanishingAtZero, eval_mul, eval_C, eval_X, eval_prod, eval_sub]
  apply inv_mul_cancel₀
  apply mul_ne_zero (Int.cast_ne_zero.2 hk)
  rw [Finset.prod_ne_zero_iff]
  intro s hs
  rw [sub_ne_zero]
  intro h
  have h' : k = s := Int.cast_injective h
  simp only [Finset.mem_erase] at hs
  exact hs.2.1 h'.symm

theorem lagrangeVanishingAtZero_other (S : Finset ℤ) (k s : ℤ) (hs : s ∈ S ∨ s = 0) (hsk : s ≠ k) :
    (lagrangeVanishingAtZero K S k).eval (s : K) = 0 := by
  simp only [lagrangeVanishingAtZero, eval_mul, eval_C, eval_X, eval_prod, eval_sub]
  by_cases h0 : s = 0
  · simp [h0]
  · have hm : s ∈ (S.erase k).erase 0 := by
      simp only [Finset.mem_erase]
      exact ⟨h0, hsk, hs.resolve_right h0⟩
    rw [Finset.prod_eq_zero (f := fun x : ℤ => (s : K) - (x : K)) hm (sub_self _)]
    simp

theorem finsum_eval_mul_eq_sum_moments (μ : ℤ → ℕ) (hμ : {k | μ k ≠ 0}.Finite) (f : K[X]) :
    ∑ᶠ k : ℤ, f.eval (k : K) * (μ k : K) =
      f.sum fun j a => a * ∑ᶠ k : ℤ, (k : K) ^ j * (μ k : K) := by
  have e : ∀ g : ℤ → K, ∑ᶠ k : ℤ, g k * (μ k : K) = ∑ k ∈ hμ.toFinset, g k * (μ k : K) := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro k hk
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, Nat.cast_eq_zero] at hk
    simpa using hk.2
  rw [e fun k => f.eval (k : K)]
  simp only [fun j : ℕ => e fun k => (k : K) ^ j, Polynomial.sum_def, eval_eq_sum, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mom_key {I T : Type} (τ : I → T) (μ : I → ℤ → ℕ) (μ0 : ℤ → ℕ)
    (hμ : ∀ i, {k | μ i k ≠ 0}.Finite) (hμ0 : {k | μ0 k ≠ 0}.Finite) (L : ℕ → T → K)
    (h : ∀ i j, 1 ≤ j → ∑ᶠ k : ℤ, (k : K) ^ j * (μ i k : K) =
      (∑ᶠ k : ℤ, (k : K) ^ j * (μ0 k : K)) + L j (τ i))
    (S : Finset ℤ) (k : ℤ) (hk : k ≠ 0) (i : I) (h1 : ∀ s, μ i s ≠ 0 → s ∈ S ∨ s = 0)
    (h2 : ∀ s, μ0 s ≠ 0 → s ∈ S ∨ s = 0) :
    (μ i k : K) = μ0 k + (lagrangeVanishingAtZero K S k).sum fun j a => a * L j (τ i) := by
  have single : ∀ ν : ℤ → ℕ, (∀ s, ν s ≠ 0 → s ∈ S ∨ s = 0) →
      ∑ᶠ s : ℤ, (lagrangeVanishingAtZero K S k).eval (s : K) * (ν s : K) = ν k := by
    intro ν hν
    rw [finsum_eq_single _ k, lagrangeVanishingAtZero_self S k hk, one_mul]
    intro s hs
    by_cases h0 : ν s = 0
    · simp [h0]
    · rw [lagrangeVanishingAtZero_other S k s (hν s h0) hs, zero_mul]
  rw [← single (μ i) h1, ← single μ0 h2, finsum_eval_mul_eq_sum_moments _ (hμ i), finsum_eval_mul_eq_sum_moments _ hμ0]
  simp only [Polynomial.sum_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exfalso
      rw [mem_support_iff, h0] at hj
      exact hj (lagrangeVanishingAtZero_coeff S k)
    · exact h0
  rw [h i j hj1]
  ring

theorem exists_poly_multiplicity_eq_of_moments {I T : Type} [Finite T] (τ : I → T) (μ : I → ℤ → ℕ) (μ0 : ℤ → ℕ)
    (hμ : ∀ i, {k | μ i k ≠ 0}.Finite) (hμ0 : {k | μ0 k ≠ 0}.Finite) (L : ℕ → T → K)
    (h : ∀ i j, 1 ≤ j → ∑ᶠ k : ℤ, (k : K) ^ j * (μ i k : K) =
      (∑ᶠ k : ℤ, (k : K) ^ j * (μ0 k : K)) + L j (τ i))
    (k : ℤ) (hk : k ≠ 0) :
    ∃ f : K[X], ∀ i, (μ i k : K) = μ0 k + f.sum fun j a => a * L j (τ i) := by
  classical
  cases nonempty_fintype T
  have hb : ∀ i i', τ i = τ i' → ∀ s : ℤ, s ≠ 0 → μ i s = μ i' s := by
    intro i i' hii s hs
    have a1 := mom_key τ μ μ0 hμ hμ0 L h
      ((hμ i).toFinset ∪ (hμ i').toFinset ∪ hμ0.toFinset) s hs i
      (fun s hs => Or.inl (by simp [hs])) (fun s hs => Or.inl (by simp [hs]))
    have a2 := mom_key τ μ μ0 hμ hμ0 L h
      ((hμ i).toFinset ∪ (hμ i').toFinset ∪ hμ0.toFinset) s hs i'
      (fun s hs => Or.inl (by simp [hs])) (fun s hs => Or.inl (by simp [hs]))
    rw [← hii, ← a1] at a2
    exact (Nat.cast_injective a2).symm
  let St : T → Finset ℤ := fun t => if ht : ∃ i, τ i = t then (hμ ht.choose).toFinset else ∅
  refine ⟨lagrangeVanishingAtZero K (hμ0.toFinset ∪ Finset.univ.biUnion St) k, fun i => ?_⟩
  apply mom_key τ μ μ0 hμ hμ0 L h _ k hk i
  · intro s hs
    by_cases h0 : s = 0
    · exact Or.inr h0
    · left
      have ht : ∃ i', τ i' = τ i := ⟨i, rfl⟩
      rw [Finset.mem_union, Finset.mem_biUnion]
      refine Or.inr ⟨τ i, Finset.mem_univ _, ?_⟩
      simp only [St, dif_pos ht, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rwa [hb _ i ht.choose_spec s h0]
  · intro s hs
    exact Or.inl (by simp [hs])

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.U1
