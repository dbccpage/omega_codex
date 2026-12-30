import Mathlib

namespace AbsoluteGrothendieck.UniformWeights.Jet
noncomputable section
open Classical

theorem hodgeTateJets_key {K V J L : Type} [Field K] [AddCommGroup V] [Module K V] (A : J → V →+ V) (τ : J → K →+* K)
    (hA : ∀ (σ : J) (c : K) (v : V), A σ (c • v) = τ σ c • A σ v) (lam : L → J → K) (S : Submodule K V)
    (hS : ∀ σ : J, ∀ v ∈ S, A σ v ∈ S) (f : V) (hf : f ∈ S)
    (hE : f ∈ Submodule.span K {v : V | ∃ k : L, ∀ σ : J, A σ v = lam k σ • v}) :
    f ∈ Submodule.span K {v : V | v ∈ S ∧ ∃ k : L, ∀ σ : J, A σ v = lam k σ • v} := by
  obtain ⟨m, t, e, rfl⟩ := Submodule.mem_span_set'.1 hE
  choose k hk using fun i : Fin m => (e i).2
  let lc : (Fin m → K) → V := fun c => ∑ i, c i • (e i : V)
  let sp : (Fin m → K) → Finset (Fin m) := fun c => Finset.univ.filter fun i => c i ≠ 0
  have hlin : ∀ (c c' : Fin m → K) (a : K), lc (c - a • c') = lc c - a • lc c' := by
    intro c c' a
    simp only [lc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum,
      mul_smul]
  have main : ∀ (n : ℕ) (c : Fin m → K), (sp c).card = n → lc c ∈ S →
      lc c ∈ Submodule.span K {v : V | v ∈ S ∧ ∃ k : L, ∀ σ : J, A σ v = lam k σ • v} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hcS
      by_cases h0 : c = 0
      · have : lc c = 0 := by simp [lc, h0]
        rw [this]; exact Submodule.zero_mem _
      obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (funext h)
      by_cases hex : ∃ c' : Fin m → K, c' ≠ 0 ∧ sp c' ⊂ sp c ∧ lc c' ∈ S
      · obtain ⟨c', h1, h2, h3⟩ := hex
        obtain ⟨i, hi⟩ : ∃ i, c' i ≠ 0 := by
          by_contra h
          push Not at h
          exact h1 (funext h)
        have m1 := ih _ (hc ▸ Finset.card_lt_card h2) c' rfl h3
        have hsub : sp (c - (c i / c' i) • c') ⊂ sp c := by
          refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, h2.1 (by simp [sp, hi]), ?_⟩
          · intro l hl
            simp only [sp, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
            intro hz
            have : c' l = 0 := by
              by_contra hne
              have := h2.1 (show l ∈ sp c' by simp [sp, hne])
              simp [sp, hz] at this
            simp [hz, this] at hl
          · simp [sp, div_mul_cancel₀ _ hi]
        have m2 := ih _ (hc ▸ Finset.card_lt_card hsub) _ rfl
          (by rw [hlin]; exact S.sub_mem hcS (S.smul_mem _ h3))
        have : lc c = lc (c - (c i / c' i) • c') + (c i / c' i) • lc c' := by rw [hlin]; abel
        rw [this]
        exact Submodule.add_mem _ m2 (Submodule.smul_mem _ _ m1)
      · have hv : (c i0)⁻¹ • lc c ∈ S := S.smul_mem _ hcS
        have heig : ∀ σ, A σ ((c i0)⁻¹ • lc c) = lam (k i0) σ • ((c i0)⁻¹ • lc c) := by
          intro σ
          let c'' : Fin m → K := fun i => τ σ ((c i0)⁻¹ * c i) * lam (k i) σ - lam (k i0) σ * ((c i0)⁻¹ * c i)
          have e1 : lc c'' = A σ ((c i0)⁻¹ • lc c) - lam (k i0) σ • ((c i0)⁻¹ • lc c) := by
            simp only [lc, c'', Finset.smul_sum, map_sum, smul_smul, hA, hk, sub_smul, Finset.sum_sub_distrib]
          have e2 : c'' = 0 := by
            by_contra hne
            refine hex ⟨c'', hne, ?_, e1 ▸ S.sub_mem (hS σ _ hv) (S.smul_mem _ hv)⟩
            refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i0, by simp [sp, hi0], ?_⟩
            · intro l hl
              simp only [sp, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              intro hz
              simp [c'', hz] at hl
            · simp only [sp, c'', Finset.mem_filter, inv_mul_cancel₀ hi0, map_one]
              simp
          have e3 : lc c'' = 0 := by simp [lc, e2]
          exact sub_eq_zero.1 (e1 ▸ e3)
        have : lc c = c i0 • ((c i0)⁻¹ • lc c) := by rw [smul_smul, mul_inv_cancel₀ hi0, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hv, k i0, heig⟩)
  exact main _ t rfl hf

end
end AbsoluteGrothendieck.UniformWeights.Jet
