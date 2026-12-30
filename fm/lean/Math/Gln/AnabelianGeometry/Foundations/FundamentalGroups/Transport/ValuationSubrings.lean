import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringImage₂

variable {K K' : Type} [Field K] [Field K'] (φ : K ≃+* K')

def valuationSubringMap (W : ValuationSubring K) : ValuationSubring K' := W.comap φ.symm.toRingHom

theorem mem_valuationSubringMap (W : ValuationSubring K) (x : K') : x ∈ valuationSubringMap φ W ↔ φ.symm x ∈ W := Iff.rfl

theorem valuationSubringMap_spec (W : ValuationSubring K) (x : K) : x ∈ W ↔ φ x ∈ valuationSubringMap φ W := by
  rw [mem_valuationSubringMap, RingEquiv.symm_apply_apply]

theorem valuation_isEquiv_comap_of_mem_iff₂ {W : ValuationSubring K} {W' : ValuationSubring K'} (h : ∀ x, x ∈ W ↔ φ x ∈ W') :
    W.valuation.IsEquiv (W'.valuation.comap φ.toRingHom) :=
  Valuation.isEquiv_of_val_le_one fun x => by
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.valuation_le_one_iff]
    exact h x

theorem valuation_le_iff_map_of_mem_iff {W : ValuationSubring K} {W' : ValuationSubring K'} (h : ∀ x, x ∈ W ↔ φ x ∈ W')
    (a b : K) : W.valuation a ≤ W.valuation b ↔ W'.valuation (φ a) ≤ W'.valuation (φ b) :=
  valuation_isEquiv_comap_of_mem_iff₂ φ h a b

theorem valuation_eq_one_iff_map_of_mem_iff {W : ValuationSubring K} {W' : ValuationSubring K'} (h : ∀ x, x ∈ W ↔ φ x ∈ W')
    (a : K) : W.valuation a = 1 ↔ W'.valuation (φ a) = 1 :=
  (valuation_isEquiv_comap_of_mem_iff₂ φ h).eq_one_iff_eq_one

theorem valuation_lt_one_iff_map_of_mem_iff {W : ValuationSubring K} {W' : ValuationSubring K'} (h : ∀ x, x ∈ W ↔ φ x ∈ W')
    (a : K) : W.valuation a < 1 ↔ W'.valuation (φ a) < 1 :=
  (valuation_isEquiv_comap_of_mem_iff₂ φ h).lt_one_iff_lt_one

theorem valuationSubring_eq_top_iff_of_mem_iff {W : ValuationSubring K} {W' : ValuationSubring K'} (h : ∀ x, x ∈ W ↔ φ x ∈ W') :
    W = ⊤ ↔ W' = ⊤ := by
  rw [eq_top_iff, eq_top_iff]
  constructor
  · intro hW y _
    have := (h (φ.symm y)).1 (hW trivial)
    rwa [RingEquiv.apply_symm_apply] at this
  · intro hW x _
    exact (h x).2 (hW trivial)

end ValuationSubringImage₂
end G
end PadicSections
