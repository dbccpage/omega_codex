import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_le_iff_div_mem₃ {F : Type} [Field F] (R : ValuationSubring F) (a b : F) (hb : b ≠ 0) :
    R.valuation a ≤ R.valuation b ↔ a / b ∈ R := by
  rw [← R.valuation_le_one_iff, map_div₀, div_le_one₀ (R.valuation.pos_iff.2 hb)]

theorem valuation_comap_le_iff₃ {A B : Type} [Field A] [Field B] (ψ : A →+* B) (W : ValuationSubring B)
    (x y : A) :
    (W.comap ψ).valuation x ≤ (W.comap ψ).valuation y ↔ W.valuation (ψ x) ≤ W.valuation (ψ y) := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, map_zero, map_zero]
    constructor
    · intro h
      have h0 : (W.comap ψ).valuation x = 0 := le_antisymm h zero_le
      rw [Valuation.zero_iff] at h0
      rw [h0, map_zero, map_zero]
    · intro h
      have h0 : W.valuation (ψ x) = 0 := le_antisymm h zero_le
      rw [Valuation.zero_iff, map_eq_zero] at h0
      rw [h0, map_zero]
  · have hy' : ψ y ≠ 0 := (map_ne_zero ψ).2 hy
    rw [valuation_le_iff_div_mem₃ _ _ _ hy, valuation_le_iff_div_mem₃ _ _ _ hy', ValuationSubring.mem_comap, map_div₀]

theorem valuation_comap_le_zpow_iff {A B : Type} [Field A] [Field B] (ψ : A →+* B) (W : ValuationSubring B)
    (x y : A) (m : ℤ) :
    (W.comap ψ).valuation x ≤ (W.comap ψ).valuation y ^ m ↔
      W.valuation (ψ x) ≤ W.valuation (ψ y) ^ m := by
  rw [← map_zpow₀, ← map_zpow₀, valuation_comap_le_iff₃, map_zpow₀]

theorem valuation_comap_lt_iff₂ {A B : Type} [Field A] [Field B] (ψ : A →+* B) (W : ValuationSubring B)
    (x y : A) :
    (W.comap ψ).valuation x < (W.comap ψ).valuation y ↔ W.valuation (ψ x) < W.valuation (ψ y) := by
  rw [← not_le, ← not_le, valuation_comap_le_iff₃]

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def PlaceComapRingEquiv (hc : ∀ (R : ValuationSubring F) (c : k), algebraMap k F c ∈ R) (σ : F ≃+* F)
    (W : HPlace k F) : HPlace k F :=
  ⟨W.1.comap (σ : F →+* F), fun c => hc _ c, by
    intro h
    apply W.2.2
    rw [eq_top_iff]
    intro y _
    have : σ.symm y ∈ W.1.comap (σ : F →+* F) := by rw [h]; trivial
    rw [ValuationSubring.mem_comap] at this
    simpa using this⟩

theorem isUnif_placeComapRingEquiv (hc : ∀ (R : ValuationSubring F) (c : k), algebraMap k F c ∈ R) (σ : F ≃+* F)
    (W : HPlace k F) (t : F) (ht : IsUnif W t) : IsUnif (PlaceComapRingEquiv hc σ W) (σ.symm t) := by
  have e : (σ : F →+* F) (σ.symm t) = t := σ.apply_symm_apply t
  refine ⟨?_, fun a ha => ?_⟩
  · show (W.1.comap (σ : F →+* F)).valuation (σ.symm t) < 1
    rw [← map_one (W.1.comap (σ : F →+* F)).valuation, valuation_comap_lt_iff₂, e, map_one, map_one]
    exact ht.1
  · change (W.1.comap (σ : F →+* F)).valuation a < 1 at ha
    show (W.1.comap (σ : F →+* F)).valuation a ≤ (W.1.comap (σ : F →+* F)).valuation (σ.symm t)
    rw [valuation_comap_le_iff₃, e]
    rw [← map_one (W.1.comap (σ : F →+* F)).valuation, valuation_comap_lt_iff₂, map_one, map_one] at ha
    exact ht.2 _ ha

theorem inL_map_of_placeComapRingEquiv_invariant (hc : ∀ (R : ValuationSubring F) (c : k), algebraMap k F c ∈ R) (σ : F ≃+* F)
    (D : HDiv k F) (hD : ∀ W, D (PlaceComapRingEquiv hc σ W) = D W) (f : F) (hf : InL D f) :
    InL D (σ f) := by
  intro W t ht
  have h := hf (PlaceComapRingEquiv hc σ W) (σ.symm t) (isUnif_placeComapRingEquiv hc σ W t ht)
  rw [hD] at h
  change (W.1.comap (σ : F →+* F)).valuation f ≤
    (W.1.comap (σ : F →+* F)).valuation (σ.symm t) ^ (-(D W)) at h
  rw [valuation_comap_le_zpow_iff] at h
  simpa using h

end

end G
end PadicSections

end
