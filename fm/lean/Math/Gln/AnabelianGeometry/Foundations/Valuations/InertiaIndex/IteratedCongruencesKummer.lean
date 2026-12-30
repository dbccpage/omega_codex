import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem valuation_comap_le_iff₂ {K F : Type} [Field K] [Field F] (f : K →+* F) (W : ValuationSubring F)
    (a b : K) : (W.comap f).valuation a ≤ (W.comap f).valuation b ↔
      W.valuation (f a) ≤ W.valuation (f b) := by
  have he : (W.comap f).valuation.IsEquiv (W.valuation.comap f) := by
    rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
    ext x
    simp [Valuation.mem_valuationSubring_iff, ValuationSubring.valuation_le_one_iff]
  exact he a b

theorem valuation_comap_eq_iff₂ {K F : Type} [Field K] [Field F] (f : K →+* F) (W : ValuationSubring F)
    (a b : K) : (W.comap f).valuation a = (W.comap f).valuation b ↔
      W.valuation (f a) = W.valuation (f b) := by
  constructor
  · intro h
    exact le_antisymm ((valuation_comap_le_iff₂ f W a b).1 h.le) ((valuation_comap_le_iff₂ f W b a).1 h.ge)
  · intro h
    exact le_antisymm ((valuation_comap_le_iff₂ f W a b).2 h.le) ((valuation_comap_le_iff₂ f W b a).2 h.ge)

theorem valuation_ringEquiv_lt_one_iff {F : Type} [Field F] (W : ValuationSubring F) (f : F ≃+* F)
    (h : ∀ a, f a ∈ W ↔ a ∈ W) (a : F) : W.valuation (f a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h,
    map_eq_zero_iff _ f.injective]

theorem const_eq_zero_of_valuation_lt_one {R F : Type} [Field R] [Field F] [Algebra R F] (W : ValuationSubring F)
    (hR : ∀ c : R, algebraMap R F c ∈ W) (c : R) (hc : W.valuation (algebraMap R F c) < 1) :
    c = 0 := by
  by_contra h0
  have h1 : W.valuation (algebraMap R F c) ≤ 1 := (W.valuation_le_one_iff _).2 (hR c)
  have h2 : W.valuation (algebraMap R F c⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 (hR c⁻¹)
  have hne : algebraMap R F c ≠ 0 := (map_ne_zero _).2 h0
  rw [map_inv₀, map_inv₀] at h2
  have h3 : 1 ≤ W.valuation (algebraMap R F c) := by
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne))).1 h2
  exact absurd hc (not_lt.2 h3)

theorem valuation_pow_ratio_sub_const_pow_lt_one {R F : Type} [CommRing R] [Field F] [Algebra R F] (W : ValuationSubring F)
    (σ : F ≃ₐ[R] F) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) (c : R) (hc : algebraMap R F c ∈ W)
    (y : F) (hy : y ≠ 0) (h1 : W.valuation (σ y / y - algebraMap R F c) < 1) :
    ∀ j : ℕ, W.valuation ((σ ^ j) y / y - algebraMap R F c ^ j) < 1 := by
  have hσ' : ∀ a, σ.toRingEquiv a ∈ W ↔ a ∈ W := hσ
  have hcle : W.valuation (algebraMap R F c) ≤ 1 := (W.valuation_le_one_iff _).2 hc
  have hσy : σ y ≠ 0 := (map_ne_zero σ).2 hy
  intro j
  induction j with
  | zero => simp [div_self hy]
  | succ j ih =>
    set u := (σ ^ j) y / y
    set w := σ y / y
    set α := algebraMap R F c ^ j
    set β := algebraMap R F c
    have hαle : W.valuation α ≤ 1 := by
      simp only [α, map_pow]; exact pow_le_one₀ zero_le hcle
    have hσα : σ α = α := by simp [α]
    have e : (σ ^ (j + 1)) y / y = σ u * w := by
      simp only [u, w, pow_succ', AlgEquiv.mul_apply, map_div₀]
      field_simp
    have hsu : W.valuation (σ u - α) < 1 := by
      have := (valuation_ringEquiv_lt_one_iff W σ.toRingEquiv hσ' (u - α)).2 ih
      simpa [hσα] using this
    have hsule : W.valuation (σ u) ≤ 1 := by
      have e2 : σ u = (σ u - α) + α := by ring
      rw [e2]
      exact (Valuation.map_add _ _ _).trans (max_le hsu.le hαle)
    have e3 : σ u * w - α * β = σ u * (w - β) + β * (σ u - α) := by ring
    rw [e, pow_succ, e3]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc W.valuation (σ u) * W.valuation (w - β) ≤ 1 * W.valuation (w - β) :=
            mul_le_mul_left hsule _
        _ < 1 := by rw [one_mul]; exact h1
    · rw [map_mul]
      calc W.valuation β * W.valuation (σ u - α) ≤ 1 * W.valuation (σ u - α) :=
            mul_le_mul_left hcle _
        _ < 1 := by rw [one_mul]; exact hsu

end G
end PadicSections

end
