import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
open Filter Topology

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem exists_exact {V κ : Type} [AddCommGroup V] [Module K V] (Λ : Set V)
    (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a + b ∈ Λ) (f : κ → V →ₗ[K] K) (t : κ → K) (P : Submodule K V)
    [hP : FiniteDimensional K P] (habs : ∀ e ∈ P, ∃ r > 0, ∀ c, v c ≤ r → c • e ∈ Λ) (a : ℕ → V)
    (ha : ∀ n, a n - a 0 ∈ P) (haΛ : ∀ᶠ n in atTop, a n ∈ Λ)
    (h : ∀ k, Tendsto (fun n => v (t k - f k (a n))) atTop (𝓝 0)) : ∃ a ∈ Λ, ∀ k, f k a = t k := by
  induction hn : Module.finrank K P using Nat.strong_induction_on generalizing P a with | _ m ih
  by_cases h₀ : ∀ k, ∀ e ∈ P, f k e = 0
  · have h₁ k n : f k (a n) = f k (a 0) := by rw [← sub_eq_zero, ← map_sub, h₀ k _ (ha n)]
    obtain ⟨n, hn⟩ := haΛ.exists
    refine ⟨a n, hn, fun k => ?_⟩
    have := tendsto_const_nhds_iff.1 ((h k).congr fun n => by rw [h₁] :
      Tendsto (fun _ : ℕ => v (t k - f k (a 0))) atTop (𝓝 0))
    rw [h₁, sub_eq_zero.1 (v.eq_zero.1 this)]
  obtain ⟨k, e, he, hk⟩ : ∃ k, ∃ e ∈ P, f k e = 1 := by
    push Not at h₀
    obtain ⟨k, e, he, hk⟩ := h₀
    exact ⟨k, (f k e)⁻¹ • e, P.smul_mem _ he, by simp [hk]⟩
  have hlt : P ⊓ LinearMap.ker (f k) < P :=
    inf_lt_left.2 fun h => one_ne_zero (hk.symm.trans (h he))
  refine ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) (P ⊓ LinearMap.ker (f k))
    (fun e he => habs e he.1) (fun n => a n + (t k - f k (a n)) • e) (fun n => ⟨?_, by simp [hk]⟩) ?_
    (fun k' => ?_) rfl
  · rw [add_sub_add_comm]
    exact P.add_mem (ha n) (P.sub_mem (P.smul_mem _ he) (P.smul_mem _ he))
  · obtain ⟨r, hr, h'⟩ := habs e he
    filter_upwards [haΛ, (h k).eventually (ge_mem_nhds hr)] with n h₁ h₂ using hΛ _ h₁ _ (h' _ h₂)
  · refine squeeze_zero (fun _ => v.nonneg _) (fun n => ?_)
      (by simpa using (h k').add ((h k).mul_const (v (f k' e))))
    rw [map_add, map_smul, ← sub_sub, ← map_mul]
    exact v.sub_le_add _ _

theorem exists_smul_coeff_le {ι σ : Type} [Finite ι] (e : ι → MvPolynomial σ K) :
    ∃ r > 0, ∀ c, v c ≤ r → ∀ i α, v ((c • e i).coeff α) ≤ 1 := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i : Σ i, (e i).support => v ((e i.1).coeff i.2)
  refine ⟨(max M 1)⁻¹, by positivity, fun c hc i α => ?_⟩
  have : v ((e i).coeff α) ≤ max M 1 := by
    by_cases h : α ∈ (e i).support
    · exact le_max_of_le_left (hM ⟨i, α, h⟩)
    · simp [MvPolynomial.notMem_support_iff.1 h]
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_mul hc this (v.nonneg _) (by positivity)).trans inv_mul_le_one

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
