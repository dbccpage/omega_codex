import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuationInvariance.Content

namespace PadicSections
namespace G

theorem independent_sum_unit {k L A F M K : Type} [Field k] [Field L] [Field A] [Field F] [Field M]
    [Field K] [Algebra k L] [Algebra k A] [Algebra A F] [Algebra L F] [Algebra F M] [Algebra L K]
    (O : ValuationSubring A) (V : ValuationSubring F) (B : ValuationSubring M)
    (hcomap : B.comap (algebraMap F M) = V) (r : B →+* K)
    (r_ker : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (r_L : ∀ a : L, ∃ h : algebraMap F M (algebraMap L F a) ∈ B, r ⟨_, h⟩ = algebraMap L K a)
    (hint : ∀ a : A, algebraMap A F a ∈ V ↔ a ∈ O)
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hres : ∀ u : A, u ∈ O → ∃ c : k, O.valuation (u - algebraMap k A c) < 1)
    {n : ℕ} (b : Fin n → L) (hb : LinearIndependent k b) (u : Fin n → A) (hu : ∀ i, u i ∈ O)
    (j : Fin n) (hj : (u j)⁻¹ ∈ O) (hj0 : u j ≠ 0) :
    (∑ i, algebraMap A F (u i) * algebraMap L F (b i)) ∈ V ∧
      (∑ i, algebraMap A F (u i) * algebraMap L F (b i)) ≠ 0 ∧
      (∑ i, algebraMap A F (u i) * algebraMap L F (b i))⁻¹ ∈ V := by
  have hmemB : ∀ x : F, algebraMap F M x ∈ B ↔ x ∈ V := by
    intro x; rw [← hcomap]; rfl
  have hLV : ∀ a : L, algebraMap L F a ∈ V := fun a => (hmemB _).1 (r_L a).1
  have hAV : ∀ a : A, a ∈ O → algebraMap A F a ∈ V := fun a ha => (hint a).2 ha
  set p := ∑ i, algebraMap A F (u i) * algebraMap L F (b i) with hp
  have hpV : p ∈ V := sum_mem fun i _ => mul_mem (hAV _ (hu i)) (hLV _)
  choose c hc using fun i => hres (u i) (hu i)
  set ℓ : L := ∑ i, c i • b i with hℓ
  have hcj : c j ≠ 0 := by
    intro h0
    have h1 := hc j
    rw [h0, map_zero, sub_zero] at h1
    exact ((valuation_lt_one_iff_inv_not_mem₆ O (u j) hj0).1 h1) hj
  have hℓ0 : ℓ ≠ 0 := by
    intro h0
    exact hcj ((Fintype.linearIndependent_iff.1 hb) c h0 j)
  have hmv : ∀ m : A, O.valuation m < 1 → B.valuation (algebraMap F M (algebraMap A F m)) < 1 := by
    intro m hm
    by_cases hm0 : m = 0
    · rw [hm0, map_zero, map_zero, map_zero]; exact zero_lt_one
    have hne : algebraMap F M (algebraMap A F m) ≠ 0 := by
      rw [ne_eq, map_eq_zero, map_eq_zero]; exact hm0
    rw [valuation_lt_one_iff_inv_not_mem₆ B _ hne, ← map_inv₀, ← map_inv₀, hmemB, hint]
    exact (valuation_lt_one_iff_inv_not_mem₆ O m hm0).1 hm
  have hpq : p = algebraMap L F ℓ +
      ∑ i, algebraMap A F (u i - algebraMap k A (c i)) * algebraMap L F (b i) := by
    simp only [hp, hℓ, map_sum, map_sub, sub_mul, Finset.sum_sub_distrib, Algebra.smul_def,
      map_mul, ← hk]
    ring
  have hDv : B.valuation (algebraMap F M
      (∑ i, algebraMap A F (u i - algebraMap k A (c i)) * algebraMap L F (b i))) < 1 := by
    rw [map_sum]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [map_mul, map_mul]
    have h2 : B.valuation (algebraMap F M (algebraMap L F (b i))) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (r_L (b i)).1
    calc B.valuation (algebraMap F M (algebraMap A F (u i - algebraMap k A (c i)))) *
          B.valuation (algebraMap F M (algebraMap L F (b i)))
        ≤ B.valuation (algebraMap F M (algebraMap A F (u i - algebraMap k A (c i)))) :=
          mul_le_of_le_one_right' h2
      _ < 1 := hmv _ (hc i)
  have hℓv : ¬ B.valuation (algebraMap F M (algebraMap L F ℓ)) < 1 := by
    intro h
    obtain ⟨hB, hr⟩ := r_L ℓ
    have := (r_ker ⟨_, hB⟩).2 h
    rw [hr] at this
    exact hℓ0 ((map_eq_zero _).1 this)
  have hpv : ¬ B.valuation (algebraMap F M p) < 1 := by
    intro h
    apply hℓv
    have e : algebraMap F M (algebraMap L F ℓ) = algebraMap F M p +
        -(algebraMap F M (∑ i, algebraMap A F (u i - algebraMap k A (c i)) *
          algebraMap L F (b i))) := by
      rw [hpq, map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ h (by rw [Valuation.map_neg]; exact hDv)
  have hp0 : p ≠ 0 := by
    intro h0; apply hpv; rw [h0, map_zero, map_zero]; exact zero_lt_one
  refine ⟨hpV, hp0, ?_⟩
  have hne : algebraMap F M p ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hp0
  by_contra hn
  apply hpv
  rw [valuation_lt_one_iff_inv_not_mem₆ B _ hne, ← map_inv₀, hmemB]
  exact hn

end G
end PadicSections
