import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation

namespace PadicSections
namespace G

def GLEquivOrd {ka K : Type} [Finite ka] [Field K] {l : ℕ}
    (E : IntermediateField K (M ka K l)) : Prop :=
  ∀ V : ValuationSubring (M ka K l), restrictValuationSubring E V ≠ ⊤ → ∀ f : E, f ≠ 0 →
    ∃ m : ℤ, HasOrderAtValuationSubring (restrictValuationSubring E V) f m

theorem gLEquivA_lt {R F : Type} [Field R] [Field F] (V : ValuationSubring F) (φ₁ φ₂ : R →+* F)
    (hle : ∀ a, V.valuation (φ₁ a) ≤ 1 ↔ V.valuation (φ₂ a) ≤ 1) (a : R) :
    V.valuation (φ₁ a) < 1 ↔ V.valuation (φ₂ a) < 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  have hne : ∀ φ : R →+* F, V.valuation (φ a) ≠ 0 := fun φ => by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero φ).2 ha
  have key : ∀ φ : R →+* F, V.valuation (φ a) < 1 ↔ ¬ V.valuation (φ a⁻¹) ≤ 1 := by
    intro φ
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (hne φ)), not_le]
  rw [key φ₁, key φ₂, hle]

theorem gLEquivA_val {R F : Type} [Field R] [Field F] (V : ValuationSubring F)
    (φ₁ φ₂ : R →+* F) (hs₁ : Function.Surjective φ₁) (hs₂ : Function.Surjective φ₂)
    (hle : ∀ a, V.valuation (φ₁ a) ≤ 1 ↔ V.valuation (φ₂ a) ≤ 1)
    (hord : ∀ f : F, f ≠ 0 → ∃ m : ℤ, HasOrderAtValuationSubring V f m) (a : R) :
    V.valuation (φ₁ a) = V.valuation (φ₂ a) := by
  obtain ⟨m₀, t₀, ht₀, hmax₀, -⟩ := hord 1 one_ne_zero
  have hpow : ∀ f : F, f ≠ 0 → ∃ m : ℤ, V.valuation f = V.valuation t₀ ^ m := by
    intro f hf
    obtain ⟨m, t, ht, hmax, e⟩ := hord f hf
    exact ⟨m, by rw [e, le_antisymm (hmax₀ _ ht) (hmax _ ht₀)]⟩
  by_cases ha : a = 0
  · subst ha; simp
  by_cases h0 : t₀ = 0
  · have h1 : ∀ f : F, f ≠ 0 → V.valuation f = 1 := by
      intro f hf
      obtain ⟨m, e⟩ := hpow f hf
      rw [h0, map_zero] at e
      by_cases hm : m = 0
      · rw [e, hm, zpow_zero]
      · rw [zero_zpow m hm] at e; exact absurd e ((Valuation.ne_zero_iff _).2 hf)
    rw [h1 _ ((map_ne_zero φ₁).2 ha), h1 _ ((map_ne_zero φ₂).2 ha)]
  obtain ⟨a₀, ha₀⟩ := hs₂ t₀
  have ha₀0 : a₀ ≠ 0 := by rintro rfl; exact h0 (by rw [← ha₀, map_zero])
  have hδ0 : V.valuation t₀ ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have e₁ : V.valuation (φ₁ a₀) = V.valuation t₀ := by
    have hlt : V.valuation (φ₁ a₀) < 1 := (gLEquivA_lt V φ₁ φ₂ hle a₀).2 (by rw [ha₀]; exact ht₀)
    refine le_antisymm (hmax₀ _ hlt) ?_
    obtain ⟨a₁, ha₁⟩ := hs₁ t₀
    have h2 : V.valuation (φ₂ a₁) < 1 := (gLEquivA_lt V φ₁ φ₂ hle a₁).1 (by rw [ha₁]; exact ht₀)
    have h3 : V.valuation (φ₂ (a₁ / a₀)) ≤ 1 := by
      rw [map_div₀, map_div₀, ha₀, div_le_one₀ (zero_lt_iff.2 hδ0)]
      exact hmax₀ _ h2
    have h4 := (hle _).2 h3
    have h5 : V.valuation (φ₁ a₀) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (map_ne_zero φ₁).2 ha₀0
    rwa [map_div₀, map_div₀, ha₁, div_le_one₀ (zero_lt_iff.2 h5)] at h4
  obtain ⟨m, hm⟩ := hpow _ ((map_ne_zero φ₂).2 ha)
  have hc0 : a * a₀ ^ (-m) ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ ha₀0)
  have hc2 : V.valuation (φ₂ (a * a₀ ^ (-m))) = 1 := by
    rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hm, ha₀, ← zpow_add₀ hδ0]; simp
  have hc1 : V.valuation (φ₁ (a * a₀ ^ (-m))) = 1 := by
    have u1 := (hle _).2 hc2.le
    have u2 := (hle (a * a₀ ^ (-m))⁻¹).2 (by rw [map_inv₀, map_inv₀, hc2, inv_one])
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2
      ((Valuation.ne_zero_iff _).2 ((map_ne_zero φ₁).2 hc0)))] at u2
    exact le_antisymm u1 u2
  have ea : a = (a * a₀ ^ (-m)) * a₀ ^ m := by
    rw [mul_assoc, ← zpow_add₀ ha₀0]; simp
  rw [hm, ea, map_mul, map_zpow₀, map_mul, map_zpow₀, hc1, e₁, one_mul]

theorem gLEquivA_ratio {R F : Type} [Field R] [Field F] (V : ValuationSubring F)
    (φ₁ φ₂ : R →+* F) (hs₁ : Function.Surjective φ₁) (hs₂ : Function.Surjective φ₂)
    (hle : ∀ a, φ₁ a ∈ V ↔ φ₂ a ∈ V)
    (hord : V ≠ ⊤ → ∀ f : F, f ≠ 0 → ∃ m : ℤ, HasOrderAtValuationSubring V f m) (a : R) (ha : a ≠ 0) :
    φ₁ a / φ₂ a ∈ V := by
  by_cases hV : V = ⊤
  · rw [hV]; exact ValuationSubring.mem_top _
  have hle' : ∀ a, V.valuation (φ₁ a) ≤ 1 ↔ V.valuation (φ₂ a) ≤ 1 := by
    intro a; rw [V.valuation_le_one_iff, V.valuation_le_one_iff]; exact hle a
  rw [← V.valuation_le_one_iff, map_div₀, gLEquivA_val V φ₁ φ₂ hs₁ hs₂ hle' (hord hV) a,
    div_self ((Valuation.ne_zero_iff _).2 ((map_ne_zero φ₂).2 ha))]

end G
end PadicSections
