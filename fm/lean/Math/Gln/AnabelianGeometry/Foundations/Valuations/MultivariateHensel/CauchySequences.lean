import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Filter Topology MonoidWithZeroHom

theorem exists_valuation_restrict_lt_unit {K Γ₀ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued K Γ₀] (γ : (ValueGroup₀ (.ofClass hv.v))ˣ) :
    ∃ x : K, x ≠ 0 ∧ ∀ z : K, Valued.v z < Valued.v x → Valued.v.restrict z < γ.1 := by
  obtain ⟨x, hx⟩ := ValueGroup₀.restrict₀_surjective (.ofClass hv.v) γ.1
  refine ⟨x, ?_, fun z hz => ?_⟩
  · rintro rfl
    simp only [map_zero] at hx
    exact γ.ne_zero hx.symm
  · rw [← hx, ← Valuation.restrict_def, Valuation.restrict_lt_iff]
    exact hz

theorem cauchySeq_of_valuation_sub_lt {K Γ₀ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued K Γ₀] (u : ℕ → K)
    (h : ∀ x : K, x ≠ 0 → ∃ N, ∀ m ≥ N, ∀ k ≥ N, Valued.v (u k - u m) < Valued.v x) :
    CauchySeq u := by
  rw [(Valued.hasBasis_uniformity K Γ₀).cauchySeq_iff]
  intro γ _
  obtain ⟨x, hx0, hx⟩ := exists_valuation_restrict_lt_unit γ
  obtain ⟨N, hN⟩ := h x hx0
  exact ⟨N, fun m hm k hk => hx _ (hN m hm k hk)⟩

theorem tendsto_zero_of_valuation_lt {K Γ₀ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued K Γ₀] (u : ℕ → K)
    (h : ∀ x : K, x ≠ 0 → ∃ N, ∀ k ≥ N, Valued.v (u k) < Valued.v x) :
    Tendsto u atTop (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero K Γ₀).tendsto_right_iff]
  intro γ _
  obtain ⟨x, hx0, hx⟩ := exists_valuation_restrict_lt_unit γ
  obtain ⟨N, hN⟩ := h x hx0
  rw [eventually_atTop]
  exact ⟨N, fun k hk => hx _ (hN k hk)⟩

theorem valuation_limit_completion_le {K Γ₀ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued K Γ₀] (y : ℕ → K) (r : K) (hr : r ≠ 0)
    (hy : ∀ k, Valued.v (y k) ≤ Valued.v r) (L : UniformSpace.Completion K)
    (hL : Tendsto (fun k => (y k : UniformSpace.Completion K)) atTop (𝓝 L)) :
    Valued.v L ≤ Valued.v r := by
  have hC := Valued.isClosed_integer (UniformSpace.Completion K)
  have hT : Tendsto (fun k => (y k : UniformSpace.Completion K) * (r : UniformSpace.Completion K)⁻¹)
      atTop (𝓝 (L * (r : UniformSpace.Completion K)⁻¹)) := hL.mul_const _
  have hr' : (0 : Γ₀) < Valued.v r := zero_lt_iff.mpr (by simpa using hr)
  have hmem : L * (r : UniformSpace.Completion K)⁻¹ ∈ (Valued.v).integer := by
    refine hC.mem_of_tendsto hT (Eventually.of_forall fun k => ?_)
    show Valued.v ((y k : UniformSpace.Completion K) * (r : UniformSpace.Completion K)⁻¹) ≤ 1
    rw [map_mul, map_inv₀, Valued.valuedCompletion_apply, Valued.valuedCompletion_apply,
      mul_inv_le_iff₀ hr', one_mul]
    exact hy k
  rw [Valuation.mem_integer_iff, map_mul, map_inv₀, Valued.valuedCompletion_apply,
    mul_inv_le_iff₀ hr', one_mul] at hmem
  exact hmem

end G
end PadicSections
