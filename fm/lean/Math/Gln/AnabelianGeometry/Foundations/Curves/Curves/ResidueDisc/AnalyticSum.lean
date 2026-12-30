import Mathlib

namespace PadicSections
namespace K

def PadicAnalyticSumFromBounds : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (b : ℕ → E) (ta c : E),
    (∀ i, b i ∈ (PadicComplexInt q).comap io) → ta ∈ (PadicComplexInt q).comap io →
    ((PadicComplexInt q).comap io).valuation ta < 1 →
    (∀ n : ℕ, ((PadicComplexInt q).comap io).valuation
      (c - ∑ i ∈ Finset.range n, b i * ta ^ i) ≤ ((PadicComplexInt q).comap io).valuation ta ^ n) →
    HasSum (fun n => io (b n) * io ta ^ n) (io c)

theorem padicComplexInt_mem_iff_norm_le (q : ℕ) [Fact q.Prime] (z : ℂ_[q]) : z ∈ PadicComplexInt q ↔ ‖z‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[q]) (Γ₀ := NNReal) (x := z)).symm

theorem comap_valuation_le_iff_norm_le {q : ℕ} [Fact q.Prime] {E : Type} [Field E] (io : E →+* ℂ_[q]) (x y : E) :
    ((PadicComplexInt q).comap io).valuation x ≤ ((PadicComplexInt q).comap io).valuation y ↔
      ‖io x‖ ≤ ‖io y‖ := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, map_zero, norm_zero]
    constructor
    · intro h
      have h0 : ((PadicComplexInt q).comap io).valuation x = 0 := le_antisymm h zero_le
      rw [Valuation.zero_iff] at h0
      rw [h0, map_zero, norm_zero]
    · intro h
      have h0 : io x = 0 := norm_le_zero_iff.1 h
      rw [(map_eq_zero io).1 h0, map_zero]
  · have hyv : 0 < ((PadicComplexInt q).comap io).valuation y := (Valuation.pos_iff _).2 hy
    rw [← div_le_one₀ hyv, ← map_div₀, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap, padicComplexInt_mem_iff_norm_le, map_div₀, norm_div,
      div_le_one₀ (norm_pos_iff.2 ((map_ne_zero io).2 hy))]

theorem padicAnalyticSumFromBounds_holds : PadicAnalyticSumFromBounds := by
  intro q _ E _ io b ta c hb hta hv hbound
  have hn1 : ∀ x : E, x ∈ (PadicComplexInt q).comap io → ‖io x‖ ≤ 1 := fun x hx => by
    have := (comap_valuation_le_iff_norm_le io x 1).1 ((ValuationSubring.valuation_le_one_iff _ x).2 hx)
    simpa using this
  have hr : ‖io ta‖ < 1 := by
    rw [← not_le]; intro h
    have := (comap_valuation_le_iff_norm_le io 1 ta).2 (by simpa using h)
    rw [map_one] at this
    exact absurd hv (not_lt.2 this)
  have hterm : ∀ n, ‖io (b n) * io ta ^ n‖ ≤ ‖io ta‖ ^ n := fun n => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hn1 _ (hb n))
  have hs : Summable (fun n => io (b n) * io ta ^ n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hr) hterm
  rw [hs.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr)
  have h0 := hbound n
  rw [← map_pow] at h0
  have h1 := (comap_valuation_le_iff_norm_le io (c - ∑ i ∈ Finset.range n, b i * ta ^ i) (ta ^ n)).1 h0
  rw [map_sub, map_sum] at h1
  simp only [map_mul, map_pow, norm_pow] at h1
  rw [norm_sub_rev]
  exact h1

end K
end PadicSections
