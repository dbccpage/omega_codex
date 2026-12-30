import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open Polynomial IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsGalois K F]

theorem df_tr (W : ValuationSubring F) {y : F}
    (hy : ∀ σ : F ≃ₐ[K] F, (∀ a, σ a ∈ W ↔ a ∈ W) → σ y = y) (τ : F ≃ₐ[K] F) (hτ : τ y ≠ y) :
    ∃ e ∈ K⟮y⟯, (∀ σ : F ≃ₐ[K] F, W.valuation (σ e) ≤ 1) ∧ W.valuation (e - 1) < 1 ∧
      W.valuation (τ e) < 1 := by
  obtain ⟨a, ha, hne⟩ := df_kf W hy τ hτ
  obtain ⟨b, hb, hB⟩ := exists_near_one_at_integral_conjugates (K := K) W a
  have hbL : b ∈ K⟮y⟯ := (adjoin_simple_le_iff.2 ha) hb
  have hint : ∀ σ : F ≃ₐ[K] F, W.valuation (σ b) ≤ 1 := fun σ => by
    rcases le_or_gt (W.valuation (σ a)) 1 with h | h
    · have h3 := (hB σ).1 h
      have e : σ b = (σ b - 1) + 1 := by ring
      rw [e]; exact (W.valuation.map_add _ _).trans (max_le h3.le (by rw [map_one]))
    · exact ((hB σ).2 h).le
  have h1 := hB 1
  simp only [AlgEquiv.one_apply] at h1
  by_cases haW : a ∈ W
  · have hτa : τ a ∉ W := fun h => hne ⟨fun _ => haW, fun _ => h⟩
    exact ⟨b, hbL, hint, h1.1 ((W.valuation_le_one_iff a).2 haW),
      (hB τ).2 (not_le.1 fun h => hτa ((W.valuation_le_one_iff _).1 h))⟩
  · have hτa : τ a ∈ W := by
      by_contra h
      exact hne ⟨fun h' => absurd h' h, fun h' => absurd h' haW⟩
    have hb1 : W.valuation b < 1 := h1.2 (not_le.1 fun h => haW ((W.valuation_le_one_iff _).1 h))
    refine ⟨1 - b, sub_mem (one_mem _) hbL, fun σ => ?_, ?_, ?_⟩
    · rw [map_sub, map_one]
      exact (W.valuation.map_sub _ _).trans (max_le (by rw [map_one]) (hint σ))
    · have e : 1 - b - 1 = -b := by ring
      rw [e, Valuation.map_neg]; exact hb1
    · rw [map_sub, map_one, Valuation.map_sub_swap]
      exact (hB τ).1 ((W.valuation_le_one_iff _).2 hτa)

omit [IsGalois K F] [Algebra K F] [Field K] in
theorem valuation_mul_sub_one_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {x y : F}
    (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) (hy1 : v y ≤ 1) : v (x * y - 1) < 1 := by
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ hy)
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy1) hx

theorem df_e (W : ValuationSubring F) {y : F}
    (hy : ∀ σ : F ≃ₐ[K] F, (∀ a, σ a ∈ W ↔ a ∈ W) → σ y = y) :
    ∃ e ∈ K⟮y⟯, W.valuation (e - 1) < 1 ∧ ∀ σ : F ≃ₐ[K] F, σ y ≠ y → W.valuation (σ e) < 1 := by
  classical
  have hc : ∀ r : F, ∃ e ∈ K⟮y⟯, (∀ σ : F ≃ₐ[K] F, W.valuation (σ e) ≤ 1) ∧
      W.valuation (e - 1) < 1 ∧ ∀ σ : F ≃ₐ[K] F, σ y = r → r ≠ y → W.valuation (σ e) < 1 := by
    intro r
    by_cases h : ∃ τ : F ≃ₐ[K] F, τ y = r ∧ r ≠ y
    · obtain ⟨τ, h1, h2⟩ := h
      obtain ⟨e, he, a, b, c⟩ := df_tr W hy τ (h1 ▸ h2)
      exact ⟨e, he, a, b, fun σ hσ _ => by rw [df_eq he σ τ (hσ.trans h1.symm)]; exact c⟩
    · exact ⟨1, one_mem _, fun σ => by simp, by simp, fun σ hσ hr => absurd ⟨σ, hσ, hr⟩ h⟩
  choose E hE1 hE2 hE3 hE4 using hc
  have hall : ∀ S : Finset F, (∏ r ∈ S, E r) ∈ K⟮y⟯ ∧
      (∀ σ : F ≃ₐ[K] F, W.valuation (σ (∏ r ∈ S, E r)) ≤ 1) ∧
      W.valuation (∏ r ∈ S, E r - 1) < 1 := by
    intro S
    refine Finset.prod_induction E (fun x => x ∈ K⟮y⟯ ∧
      (∀ σ : F ≃ₐ[K] F, W.valuation (σ x) ≤ 1) ∧ W.valuation (x - 1) < 1) ?_ ?_ ?_
    · rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
      exact ⟨mul_mem a1 b1, fun σ => by rw [map_mul, map_mul]; exact mul_le_one' (a2 σ) (b2 σ),
        valuation_mul_sub_one_lt_one _ a3 b3 (by simpa using b2 1)⟩
    · exact ⟨one_mem _, fun σ => by simp, by simp⟩
    · exact fun r _ => ⟨hE1 r, hE2 r, hE3 r⟩
  refine ⟨∏ r ∈ ((minpoly K y).aroots F).toFinset, E r, (hall _).1, (hall _).2.2, fun σ hσ => ?_⟩
  have hr : σ y ∈ ((minpoly K y).aroots F).toFinset := by
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y),
      by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← Finset.mul_prod_erase _ E hr, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((hall _).2.1 σ)) (hE4 (σ y) σ rfl hσ)
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
