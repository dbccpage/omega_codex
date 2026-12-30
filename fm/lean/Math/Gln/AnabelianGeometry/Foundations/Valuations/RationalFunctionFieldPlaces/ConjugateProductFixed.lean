import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.KummerValue
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ChebotarevStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace ConjugateProductFixed

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval KummerValuationApprox ChebotarevFiniteFieldSplit

variable (p : ℕ) [Fact p.Prime]

theorem mem_of_close (W : ValuationSubring (RatFuncZModClosure p)) {x c : RatFuncZModClosure p} (hc : c ∈ W)
    (h : W.valuation (x - c) < 1) : x ∈ W := by
  have : x = (x - c) + c := by ring
  rw [this]; exact W.add_mem _ _ (ResidueCloseConstant.mem_of_lt W h) hc

theorem fz_close (W : ValuationSubring (RatFuncZModClosure p)) {a : RatFuncZModClosure p} (hak : a ∈ kF p)
    (hα : W.valuation (cX p - a) < 1) {w₀ : RatFuncZModClosure p} (hw₀ : w₀ ∈ kF p) {w₁ : Option (RatFuncZModClosure p)}
    (hw₁ : ∀ w ∈ w₁, w ∈ kF p ∧ w ≠ a) :
    W.valuation (fz w₀ w₁ (cX p) - fz w₀ w₁ a) < 1 ∧ fz w₀ w₁ a ∈ kF p := by
  have hX := cX_mem_valuationSubring p W hak hα
  have hnum : W.valuation ((w₀ - cX p) - (w₀ - a)) < 1 := by
    rw [show (w₀ - cX p) - (w₀ - a) = -(cX p - a) by ring, Valuation.map_neg]; exact hα
  cases w₁ with
  | none =>
    simp only [fz, Option.elim_none, div_one]
    exact ⟨hnum, (kF p).sub_mem hw₀ hak⟩
  | some w =>
    obtain ⟨hwk, hwa⟩ := hw₁ w rfl
    simp only [fz, Option.elim_some]
    have hden : W.valuation ((w - cX p) - (w - a)) < 1 := by
      rw [show (w - cX p) - (w - a) = -(cX p - a) by ring, Valuation.map_neg]; exact hα
    have hinv := close_inv p W ((kF p).sub_mem hwk hak) (sub_ne_zero.mpr hwa) hden
    refine ⟨?_, (kF p).div_mem ((kF p).sub_mem hw₀ hak) ((kF p).sub_mem hwk hak)⟩
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact close_mul p W (W.sub_mem (mem_valuationSubring_of_mem_kF p W hw₀) hX)
      (mem_valuationSubring_of_mem_kF p W ((kF p).inv_mem ((kF p).sub_mem hwk hak))) hnum hinv

theorem valuation_conjugateProduct_sub_lt_one (W : ValuationSubring (RatFuncZModClosure p)) {a : RatFuncZModClosure p} (hak : a ∈ kF p)
    (hα : W.valuation (cX p - a) < 1) (q s : ℕ) {w₀ : RatFuncZModClosure p} (hw₀ : w₀ ∈ kF p)
    {w₁ : Option (RatFuncZModClosure p)} (hw₁k : ∀ w ∈ w₁, w ∈ kF p)
    (hw₁ : ∀ j < s, ∀ w ∈ w₁, w ^ (q ^ j) ≠ a) :
    W.valuation (FrobeniusConjugateProduct q s w₀ w₁ (cX p) - FrobeniusConjugateProduct q s w₀ w₁ a) < 1 ∧ FrobeniusConjugateProduct q s w₀ w₁ a ∈ kF p := by
  induction s with
  | zero => simp [FrobeniusConjugateProduct, (kF p).one_mem]
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hw₁ j (by omega))
    have hf := fz_close p W hak hα (w₀ := w₀ ^ (q ^ s)) ((kF p).pow_mem hw₀ _)
      (w₁ := w₁.map fun w => w ^ (q ^ s)) (by
        intro w hw
        obtain ⟨w', hw', rfl⟩ := Option.mem_map.mp hw
        exact ⟨(kF p).pow_mem (hw₁k w' hw') _, hw₁ s (by omega) w' hw'⟩)
    simp only [FrobeniusConjugateProduct, Finset.prod_range_succ]
    exact ⟨close_mul p W (mem_of_close p W (mem_valuationSubring_of_mem_kF p W ih2) ih1) (mem_valuationSubring_of_mem_kF p W hf.2) ih1 hf.1,
      (kF p).mul_mem ih2 hf.2⟩

theorem conjugateProduct_ne_zero (q s : ℕ) (w₀ a : RatFuncZModClosure p) (w₁ : Option (RatFuncZModClosure p))
    (h0 : ∀ j < s, w₀ ^ (q ^ j) ≠ a) (h1 : ∀ j < s, ∀ w ∈ w₁, w ^ (q ^ j) ≠ a) :
    FrobeniusConjugateProduct q s w₀ w₁ a ≠ 0 := by
  rw [FrobeniusConjugateProduct, Finset.prod_ne_zero_iff]
  intro j hj
  have hj' := Finset.mem_range.mp hj
  cases w₁ with
  | none => simpa [fz] using sub_ne_zero.mpr (h0 j hj')
  | some w =>
    simp only [fz, Option.map_some, Option.elim_some]
    exact div_ne_zero (sub_ne_zero.mpr (h0 j hj')) (sub_ne_zero.mpr (h1 j hj' w rfl))

theorem conjugateProduct_fixed (σ : RatFuncZModGaloisGroup p) (q s : ℕ) (w₀ : RatFuncZModClosure p) (w₁ : Option (RatFuncZModClosure p))
    (h0 : ∀ j < s, σ (w₀ ^ (q ^ j)) = w₀ ^ (q ^ j))
    (h1 : ∀ j < s, ∀ w ∈ w₁, σ (w ^ (q ^ j)) = w ^ (q ^ j)) :
    σ (FrobeniusConjugateProduct q s w₀ w₁ (cX p)) = FrobeniusConjugateProduct q s w₀ w₁ (cX p) := by
  rw [FrobeniusConjugateProduct, map_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  cases w₁ with
  | none => simp [fz, h0 j hj', SplitPlaceFixedPolynomial.aut_apply_cX₂]
  | some w =>
    simp only [fz, Option.map_some, Option.elim_some, map_div₀, map_sub, h0 j hj',
      h1 j hj' w rfl, SplitPlaceFixedPolynomial.aut_apply_cX₂]

end ConjugateProductFixed
end G
end PadicSections
