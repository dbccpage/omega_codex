import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.GaloisStatements

noncomputable section
namespace PadicSections
namespace G

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₄ {L : Type} [Field L] (v : ValuationSubring L) (x : L) :
    v.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ v := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← v.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : v.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    exact (one_lt_inv_iff₀.trans (by simp [pos_iff_ne_zero, h0])).symm

theorem valuation_apply_lt_one_iff_of_conj {C : Type} [Field C] (w w₀ : ValuationSubring (HE.Cl C)) (τ : HE.GK C)
    (hτ : ∀ a, τ a ∈ w₀ ↔ a ∈ w) (a : HE.Cl C) :
    w₀.valuation (τ a) < 1 ↔ w.valuation a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₄, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₄, ← map_inv₀, hτ, map_eq_zero_iff _ τ.injective]

theorem isWildInertia_conj {C : Type} [Field C] (w w₀ : ValuationSubring (HE.Cl C)) (τ : HE.GK C)
    (hτ : ∀ a, τ a ∈ w₀ ↔ a ∈ w) (σ : HE.GK C) (h : IsWildInertia σ w) :
    IsWildInertia (τ * σ * τ⁻¹) w₀ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb : ∀ a, a = τ (τ⁻¹ a) := fun a => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨⟨fun a => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
  · change τ (σ (τ⁻¹ a)) ∈ w₀ ↔ a ∈ w₀
    conv_rhs => rw [hb a]
    rw [hτ, hτ, h1]
  · change w₀.valuation (τ (σ (τ⁻¹ a)) - a) < 1
    have ha' : τ⁻¹ a ∈ w := by rw [← hτ, ← hb]; exact ha
    conv_lhs => rw [hb a]
    rw [← map_sub, valuation_apply_lt_one_iff_of_conj w w₀ τ hτ]
    rw [← hb a]; exact h2 _ ha'
  · change w₀.valuation (τ (σ (τ⁻¹ a)) * a⁻¹ - 1) < 1
    have ha' : τ⁻¹ a ≠ 0 := by
      intro h0; apply ha; rw [hb a, h0, map_zero]
    conv_lhs => rw [hb a]
    rw [← map_inv₀, ← map_mul, ← map_one τ, ← map_sub, valuation_apply_lt_one_iff_of_conj w w₀ τ hτ]
    rw [← hb a]; exact h3 _ ha'

theorem valuationSubring_eq_top_of_comap_eq_top₃ {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (W : ValuationSubring L) (h : W.comap (algebraMap K L) = ⊤) : W = ⊤ := by
  have hK : ∀ c : K, algebraMap K L c ∈ W := fun c => by
    have : c ∈ W.comap (algebraMap K L) := h ▸ ValuationSubring.mem_top c
    exact this
  have hK1 : ∀ c : K, c ≠ 0 → W.valuation (algebraMap K L c) = 1 := fun c hc => by
    refine le_antisymm ((W.valuation_le_one_iff _).2 (hK c)) ?_
    have h1 : W.valuation (algebraMap K L c⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 (hK _)
    rw [map_inv₀, map_inv₀] at h1
    have h0 : W.valuation (algebraMap K L c) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
    exact (inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h1
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ W.zero_mem)
  set y := x⁻¹ with hy
  have hy0 : y ≠ 0 := inv_ne_zero hx0
  have hyv : W.valuation y < 1 := by
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₄]; right; rw [hy, inv_inv]; exact hx
  have hyi : IsIntegral K y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set f := minpoly K y
  have hc0 : f.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hyi hy0
  have hev : Polynomial.aeval y f = 0 := minpoly.aeval K y
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at hev
  have hrest : W.valuation (∑ i ∈ Finset.range f.natDegree, f.coeff (i + 1) • y ^ (i + 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    calc W.valuation (algebraMap K L (f.coeff (i + 1))) * W.valuation y ^ (i + 1)
        ≤ 1 * W.valuation y ^ (i + 1) :=
          mul_le_mul_left ((W.valuation_le_one_iff _).2 (hK _)) _
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le hyv (by omega)
  have heq : f.coeff 0 • y ^ 0 = -(∑ i ∈ Finset.range f.natDegree, f.coeff (i + 1) • y ^ (i + 1)) :=
    eq_neg_of_add_eq_zero_right hev
  have := congrArg W.valuation heq
  rw [Valuation.map_neg, pow_zero, Algebra.smul_def, mul_one, hK1 _ hc0] at this
  exact (lt_irrefl (1 : W.ValueGroup)) (this ▸ hrest)

end G
end PadicSections
