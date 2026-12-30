import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ExistenceStatements

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

def ElementsOfOrderAtLeast (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (P : B.HPlace k0 C) (m : ℤ) : Set Kt :=
  {x | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c m}

def ceilOrderStep (p : ℕ) (ka j : ℤ) : ℤ := ⌈((j + ka : ℤ) : ℚ) / p⌉

theorem absP_unif_ne {F : Type} [Field F] {v : ValuationSubring F} (hv : v ≠ ⊤) {t : F} (ht : OrdOne v t) :
    v.valuation t ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x, x ∉ v := by
    by_contra h; push Not at h; exact hv (top_unique fun x _ => h x)
  have hx1 : 1 < v.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx v.zero_mem
  have hlt : v.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
  have := ht.2 x⁻¹ hlt
  rw [h0, le_zero_iff, map_eq_zero] at this
  exact inv_ne_zero hx0 this

theorem absP_mono {F : Type} [Field F] {v : ValuationSubring F} (hv : v ≠ ⊤) {x : F} {m m' : ℤ}
    (h : OrderAtLeast₃ v x m) (hm : m' ≤ m) : OrderAtLeast₃ v x m' := by
  intro t ht
  refine (h t ht).trans ?_
  have h0 : 0 < v.valuation t := zero_lt_iff.2 (absP_unif_ne hv ht)
  exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le hm

theorem elementsOfOrderAtLeast_mono (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (P : B.HPlace k0 C) {m m' : ℤ} (hm : m' ≤ m) :
    ElementsOfOrderAtLeast C P m ⊆ ElementsOfOrderAtLeast C P m' := by
  rintro x ⟨c, rfl, hc⟩
  exact ⟨c, rfl, absP_mono P.2.2 hc hm⟩

theorem ceilOrderStep_shift (p : ℕ) [NeZero p] (a ka j : ℤ) :
    ceilOrderStep p ka ((p : ℤ) * a + j) = a + ceilOrderStep p ka j := by
  unfold ceilOrderStep
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have : (((p : ℤ) * a + j + ka : ℤ) : ℚ) / p = (a : ℚ) + ((j + ka : ℤ) : ℚ) / p := by
    push_cast; field_simp; ring
  rw [this, Int.ceil_intCast_add]

theorem ceilOrderStep_mono (p : ℕ) [NeZero p] (ka : ℤ) {j j' : ℤ} (h : j ≤ j') : ceilOrderStep p ka j ≤ ceilOrderStep p ka j' := by
  unfold ceilOrderStep
  apply Int.ceil_mono
  have hp : (0 : ℚ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply div_le_div_of_nonneg_right _ hp.le
  exact_mod_cast (by omega : j + ka ≤ j' + ka)

theorem ceilOrderStep_iter_mono (p : ℕ) [NeZero p] (ka : ℤ) (N : ℕ) {j j' : ℤ} (h : j ≤ j') :
    (ceilOrderStep p ka)^[N] j ≤ (ceilOrderStep p ka)^[N] j' := by
  induction N generalizing j j' with
  | zero => simpa using h
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (ceilOrderStep_mono p ka h)

theorem ceilOrderStep_rise (p : ℕ) [NeZero p] (hp : 2 ≤ p) (ka de j : ℤ) (hka : ((p : ℤ) - 1) * (de - 1) ≤ ka) :
    min (j + 1) (de - 1) ≤ ceilOrderStep p ka j := by
  unfold ceilOrderStep
  have hp0 : (0 : ℚ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
  rw [Int.le_ceil_iff]
  rcases le_or_gt (de - 1) j with hj | hj
  · have hmin : min (j + 1) (de - 1) = de - 1 := min_eq_right (by omega)
    rw [hmin, lt_div_iff₀ hp0]
    have : ((de - 1 - 1) : ℤ) * p < j + ka := by nlinarith
    exact_mod_cast this
  · have hmin : min (j + 1) (de - 1) = j + 1 := min_eq_left (by omega)
    rw [hmin, lt_div_iff₀ hp0]
    have : ((j + 1 - 1) : ℤ) * p < j + ka := by nlinarith
    exact_mod_cast this

theorem absP_iter_min (F : ℤ → ℤ) (T : ℤ) (hF : ∀ j, min (j + 1) T ≤ F j) (N : ℕ) (j : ℤ) :
    min (j + N) T ≤ F^[N] j := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih (F j))
    have := hF j
    push_cast
    rcases le_or_gt (j + 1) T with h | h
    · rw [min_eq_left h] at this
      exact min_le_min (by omega) le_rfl
    · rw [min_eq_right h.le] at this
      exact le_min (min_le_right _ _ |>.trans (by omega)) (min_le_right _ _)

theorem ceilOrderStep_rise_iter (p : ℕ) [NeZero p] (hp : 2 ≤ p) (ka de : ℤ) (hka : ((p : ℤ) - 1) * (de - 1) ≤ ka)
    (N : ℕ) (j : ℤ) : min (j + N) (de - 1) ≤ (ceilOrderStep p ka)^[N] j :=
  absP_iter_min _ _ (fun j => ceilOrderStep_rise p hp ka de j hka) N j

theorem ceilOrderStep_keep (p : ℕ) [NeZero p] (hp : 2 ≤ p) (ka de j : ℤ) (hka : ((p : ℤ) - 1) * (de - 1) ≤ ka)
    (hj : de ≤ j) : de ≤ ceilOrderStep p ka j := by
  unfold ceilOrderStep
  have hp0 : (0 : ℚ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
  rw [Int.le_ceil_iff, lt_div_iff₀ hp0]
  have : ((de - 1) : ℤ) * p < j + ka := by nlinarith
  exact_mod_cast this

theorem ceilOrderStep_keep_iter (p : ℕ) [NeZero p] (hp : 2 ≤ p) (ka de : ℤ) (hka : ((p : ℤ) - 1) * (de - 1) ≤ ka)
    (N : ℕ) (j : ℤ) (hj : de ≤ j) : de ≤ (ceilOrderStep p ka)^[N] j := by
  induction N generalizing j with
  | zero => simpa using hj
  | succ N ih =>
    rw [Function.iterate_succ_apply]; exact ih _ (ceilOrderStep_keep p hp ka de j hka hj)

end InverseFrobeniusLinearOrders
end G
end PadicSections
