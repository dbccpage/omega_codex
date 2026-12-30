import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.PowerFixesLayer

namespace PadicSections
namespace G

theorem valuation_map_eq_one_of_comap_eq {F T : Type} [Field F] [Field T] (i : F →+* T) (W : ValuationSubring T)
    (V : ValuationSubring F) (h : W.comap i = V) {u : F} (hu : u ≠ 0)
    (h1 : V.valuation u = 1) : W.valuation (i u) = 1 := by
  obtain ⟨a, b⟩ := mem_of_val_one V h1
  rw [← h, ValuationSubring.mem_comap] at a b
  rw [map_inv₀] at b
  exact valuation_eq_one_of_mem_of_inv_mem₂₁ W ((map_ne_zero i).mpr hu) a b

theorem algEquiv_pow_mem_valuationSubring_iff {L T : Type} [Field L] [Field T] [Algebra L T] (W : ValuationSubring T)
    (σ : T ≃ₐ[L] T) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) (j : ℕ) : ∀ a, (σ ^ j) a ∈ W ↔ a ∈ W := by
  induction j with
  | zero => intro a; simp
  | succ j ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ih, hσ]

theorem valuation_pow_ratio_sub_pow_lt_one {L T : Type} [Field L] [Field T] [Algebra L T] (W : ValuationSubring T)
    (σ : T ≃ₐ[L] T) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) {w : T} (hw : σ w = w)
    (hw1 : W.valuation w = 1) {y : T} (hy : y ≠ 0) (hu : W.valuation (σ y / y - w) < 1) :
    ∀ j : ℕ, W.valuation ((σ ^ j) y / y - w ^ j) < 1 := by
  intro j
  induction j with
  | zero => rw [pow_zero, pow_zero, AlgEquiv.one_apply, div_self hy, sub_self, map_zero]; exact zero_lt_one
  | succ j ih =>
    set u := σ y / y with hudef
    have hσy : σ y = u * y := by rw [hudef, div_mul_cancel₀ _ hy]
    set r := (σ ^ j) y / y with hrdef
    have hwj : (σ ^ j) w = w := algEquiv_pow_apply_eq_of_fixed σ w hw j
    have hrew : (σ ^ (j + 1)) y / y - w ^ (j + 1) =
        ((σ ^ j) (u - w)) * r + w * (r - w ^ j) := by
      rw [pow_succ, AlgEquiv.mul_apply, hσy, map_mul, map_sub, hwj, hrdef]
      field_simp
      ring
    have hr1 : W.valuation r ≤ 1 := by
      have : r = (r - w ^ j) + w ^ j := by ring
      rw [this]
      refine (Valuation.map_add _ _ _).trans (max_le ih.le ?_)
      rw [map_pow, hw1, one_pow]
    have h1 : W.valuation ((σ ^ j) (u - w)) < 1 :=
      valuation_map_lt_one_of_stabilizes W (σ ^ j) (algEquiv_pow_mem_valuationSubring_iff W σ hσ j) hu
    rw [hrew]
    apply Valuation.map_add_lt
    · rw [map_mul]
      exact mul_lt_one_of_lt_of_le h1 hr1
    · rw [map_mul, hw1, one_mul]
      exact ih

end G
end PadicSections
