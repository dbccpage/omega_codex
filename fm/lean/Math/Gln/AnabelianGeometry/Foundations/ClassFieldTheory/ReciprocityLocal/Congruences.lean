import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.Separability
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.StableRoot

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

def frobeniusCocycleProduct (ph : GK K) (u : Cl K) (q : ℕ) : ℕ → Cl K
  | 0 => 1
  | j + 1 => ph (frobeniusCocycleProduct ph u q j) * u ^ (q ^ j)

theorem frobeniusTwistedProduct_mem_constantExtension {p : ℕ} (ph : GK K) {u : Cl K} (hu : u ∈ constantExtensionSubfield p K) (q : ℕ) :
    ∀ j, frobeniusCocycleProduct ph u q j ∈ constantExtensionSubfield p K
  | 0 => Subfield.one_mem _
  | j + 1 => Subfield.mul_mem _ (frobeniusQuotientMemConstantExt_stable ph _ (frobeniusTwistedProduct_mem_constantExtension ph hu q j))
      (Subfield.pow_mem _ hu _)

theorem pow_apply_eq_frobeniusCocycleProduct_mul (ph : GK K) {u y : Cl K} {q : ℕ} (h : u * y ^ q = ph y) :
    ∀ j, (ph ^ j) y = frobeniusCocycleProduct ph u q j * y ^ (q ^ j)
  | 0 => by simp [frobeniusCocycleProduct]
  | j + 1 => by
    rw [pow_succ', AlgEquiv.mul_apply, pow_apply_eq_frobeniusCocycleProduct_mul ph h j, map_mul, map_pow, ← h, frobeniusCocycleProduct,
      mul_pow, ← pow_mul, pow_succ' q j]
    ring

theorem frobeniusTwistedProduct_eq_prod (ph : GK K) (u : Cl K) (q : ℕ) :
    ∀ j, frobeniusCocycleProduct ph u q j = ∏ i ∈ Finset.range j, ((ph ^ i) u) ^ (q ^ (j - 1 - i))
  | 0 => by simp [frobeniusCocycleProduct]
  | j + 1 => by
    rw [frobeniusCocycleProduct, frobeniusTwistedProduct_eq_prod ph u q j, map_prod, Finset.prod_range_succ']
    simp only [map_pow, pow_zero, AlgEquiv.one_apply]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [pow_succ', AlgEquiv.mul_apply]
      congr 2
      omega

theorem valuation_le_one_of_valuation_sub_lt_one₂ {w : ValuationSubring (Cl K)} {a b : Cl K} (hb : w.valuation b ≤ 1)
    (h : w.valuation (a - b) < 1) : w.valuation a ≤ 1 := by
  have : a = (a - b) + b := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h.le hb)

theorem valuation_mul_sub_mul_lt_one₈ {w : ValuationSubring (Cl K)} {a a' b b' : Cl K}
    (ha : w.valuation a ≤ 1) (hb' : w.valuation b' ≤ 1)
    (h1 : w.valuation (a - a') < 1) (h2 : w.valuation (b - b') < 1) :
    w.valuation (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) h2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hb') h1

theorem valuation_pow_sub_pow_lt_one₁₁ {w : ValuationSubring (Cl K)} {a a' : Cl K}
    (ha : w.valuation a ≤ 1) (ha' : w.valuation a' ≤ 1) (h : w.valuation (a - a') < 1) :
    ∀ e : ℕ, w.valuation (a ^ e - a' ^ e) < 1
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ, pow_succ]
    refine valuation_mul_sub_mul_lt_one₈ (by rw [map_pow]; exact pow_le_one₀ zero_le ha) ha'
      (valuation_pow_sub_pow_lt_one₁₁ ha ha' h e) h

theorem valuation_prod_sub_prod_lt_one₃ {w : ValuationSubring (Cl K)} {ι : Type} (s : Finset ι) (a a' : ι → Cl K)
    (ha : ∀ i ∈ s, w.valuation (a i) ≤ 1) (ha' : ∀ i ∈ s, w.valuation (a' i) ≤ 1)
    (h : ∀ i ∈ s, w.valuation (a i - a' i) < 1) :
    w.valuation (∏ i ∈ s, a i - ∏ i ∈ s, a' i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine valuation_mul_sub_mul_lt_one₈ (ha j (Finset.mem_insert_self j s)) ?_
      (h j (Finset.mem_insert_self j s))
      (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha' i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [map_prod]
    exact Finset.prod_le_one' (fun i hi => ha' i (Finset.mem_insert_of_mem hi))

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₉ {w : ValuationSubring (Cl K)} {z : Cl K} :
    w.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ w := by
  by_cases hz : z = 0
  · simp [hz]
  simp only [hz, false_or]
  rw [← w.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : w.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  exact (one_lt_inv₀ (zero_lt_iff.2 h0)).symm

theorem valuation_comap_galois_lt_one_iff (s : GK K) (w : ValuationSubring (Cl K)) (z : Cl K) :
    (w.comap (s : Cl K →+* Cl K)).valuation z < 1 ↔ w.valuation (s z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₉, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₉]
  have : s z = 0 ↔ z = 0 := by simp
  rw [this, ← map_inv₀]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
