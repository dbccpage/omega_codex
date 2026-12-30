import Gln.ForMathlib.CommutativeAlgebra.Generators
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.Discrete.Basic
later_mathlib

namespace FunctionField

open WithZero

variable {K : Type*} [Field K]

open Classical in
noncomputable def _root_.ValuationSubring.discreteValuation (O : ValuationSubring K) :
    Valuation K ℤᵐ⁰ :=
  if _ : IsDiscreteValuationRing O then (IsDiscreteValuationRing.maximalIdeal O).valuation K else 1

noncomputable def ord (O : ValuationSubring K) (f : K) : ℤ := O.discreteValuation.ord f

def OrdGE (O : ValuationSubring K) (e : ℤ) (f : K) : Prop := O.discreteValuation f ≤ exp (-e)

variable {O : ValuationSubring K} {e e' : ℤ} {f g π : K}

variable (O) in
theorem _root_.ValuationSubring.isEquiv_discreteValuation [IsDiscreteValuationRing O] :
    O.discreteValuation.IsEquiv O.valuation := by
  rw [ValuationSubring.discreteValuation, dif_pos ‹_›]
  exact IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv O

theorem ordGE_zero_iff [IsDiscreteValuationRing O] : OrdGE O 0 f ↔ f ∈ O :=
  O.isEquiv_discreteValuation.le_one_iff_le_one.trans (O.valuation_le_one_iff f)

theorem ordGE_zero_of_mem (hf : f ∈ O) : OrdGE O 0 f := by
  by_cases discrete : IsDiscreteValuationRing O
  · exact ordGE_zero_iff.2 hf
  · simp [OrdGE, ValuationSubring.discreteValuation, discrete, Valuation.one_apply_le_one]

theorem ordGE_iff_le_ord (hf : f ≠ 0) : OrdGE O e f ↔ e ≤ ord O f :=
  (Valuation.le_ord_iff _ hf).symm

theorem OrdGE.mono (h : OrdGE O e f) (le : e' ≤ e) : OrdGE O e' f :=
  h.trans (exp_le_exp.2 (neg_le_neg le))

theorem OrdGE.mul (hf : OrdGE O e f) (hg : OrdGE O e' g) : OrdGE O (e + e') (f * g) := by
  simpa only [OrdGE, map_mul, neg_add, exp_add] using mul_le_mul' hf hg

theorem OrdGE.pow (hf : OrdGE O e f) (j : ℕ) : OrdGE O (j * e) (f ^ j) := by
  simpa [OrdGE, ← exp_nsmul] using pow_le_pow_left' hf j

theorem ordGE_of_mem_span {k : Type*} [CommRing k] [Algebra k K] (hO : O.IsOver k) {T : Set K}
    (h : ∀ a ∈ T, OrdGE O e a) (hf : f ∈ Submodule.span k T) : OrdGE O e f :=
  O.discreteValuation.le_of_mem_span hf (fun c ↦ ordGE_zero_of_mem (hO c)) h

theorem ord_zero : ord O (0 : K) = 0 := Valuation.ord_zero _

theorem ord_one : ord O (1 : K) = 0 := Valuation.ord_one _

theorem ord_div (hf : f ≠ 0) (hg : g ≠ 0) : ord O (f / g) = ord O f - ord O g :=
  Valuation.ord_div _ hf hg

theorem ord_prod {ι : Type*} {s : Finset ι} {f : ι → K} (ne : ∀ i ∈ s, f i ≠ 0) :
    ord O (∏ i ∈ s, f i) = ∑ i ∈ s, ord O (f i) :=
  Valuation.ord_prod _ ne

theorem ord_zpow (f : K) (j : ℤ) : ord O (f ^ j) = j * ord O f := Valuation.ord_zpow _ f j

theorem ord_pow (f : K) (j : ℕ) : ord O (f ^ j) = j * ord O f := Valuation.ord_pow _ f j

theorem ordGE_ord (f : K) : OrdGE O (ord O f) f := by
  obtain rfl | hf := eq_or_ne f 0
  · simp [OrdGE]
  · exact (ordGE_iff_le_ord hf).2 le_rfl

variable [IsDiscreteValuationRing O]

theorem valuation_le_iff_ord_le (hf : f ≠ 0) (hg : g ≠ 0) :
    O.valuation f ≤ O.valuation g ↔ ord O g ≤ ord O f :=
  ((Valuation.ord_le_ord_iff _ hg hf).trans (O.isEquiv_discreteValuation f g)).symm

theorem ord_eq_zero_iff (hf : f ≠ 0) : ord O f = 0 ↔ O.valuation f = 1 :=
  (Valuation.ord_eq_zero_iff _ hf).trans O.isEquiv_discreteValuation.eq_one_iff_eq_one

theorem ord_pos_iff (hf : f ≠ 0) : 0 < ord O f ↔ O.valuation f < 1 :=
  (Valuation.ord_pos_iff _ hf).trans O.isEquiv_discreteValuation.lt_one_iff_lt_one

omit [IsDiscreteValuationRing O] in
theorem ne_zero_of_ord_eq_one (hπ : ord O π = 1) : π ≠ 0 := fun zero ↦ by
  simp [zero, ord_zero] at hπ

theorem valuation_lt_one_of_ord_eq_one (hπ : ord O π = 1) : O.valuation π < 1 :=
  (ord_pos_iff (ne_zero_of_ord_eq_one hπ)).1 (by omega)

variable (O) in
theorem exists_ord_eq_one : ∃ π, ord O π = 1 := by
  obtain ⟨π, hπ⟩ := (IsDiscreteValuationRing.maximalIdeal O).valuation_exists_uniformizer K
  refine ⟨π, ?_⟩
  rw [ord, ValuationSubring.discreteValuation, dif_pos ‹_›]
  simp [Valuation.ord, hπ]

theorem _root_.Valuation.eq_discreteValuation {v : Valuation K ℤᵐ⁰} (hv : v.valuationSubring = O)
    (hπ : v.ord π = 1) : v = O.discreteValuation := by
  subst hv
  obtain ⟨ϖ, hϖ⟩ := exists_ord_eq_one v.valuationSubring
  exact (v.isEquiv_valuation_valuationSubring.trans
    v.valuationSubring.isEquiv_discreteValuation.symm).eq_of_ord_eq_one hπ hϖ

theorem div_mem_iff_ordGE (hg : g ≠ 0) : f / g ∈ O ↔ OrdGE O (ord O g) f := by
  simp [← ordGE_zero_iff, OrdGE, ord, O.discreteValuation.apply_eq_exp_neg_ord hg, div_le_one₀]

theorem ordGE_iff_div_zpow_mem (hπ : ord O π = 1) : OrdGE O e f ↔ f / π ^ e ∈ O := by
  rw [div_mem_iff_ordGE (zpow_ne_zero e (ne_zero_of_ord_eq_one hπ)), ord_zpow, hπ, mul_one]

theorem exists_pow_mul_mem (hg : O.valuation g < 1) (f : K) : ∃ N : ℕ, g ^ N * f ∈ O := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  obtain ⟨N, lt : O.discreteValuation g ^ N < (O.discreteValuation f)⁻¹⟩ :=
    exists_pow_lt₀ (O.isEquiv_discreteValuation.lt_one_iff_lt_one.2 hg)
      (.mk0 _ (O.discreteValuation.ne_zero_iff.2 ne))⁻¹
  refine ⟨N, ordGE_zero_iff.1 ?_⟩
  simpa [OrdGE, ne] using mul_le_mul_left lt.le (O.discreteValuation f)

end FunctionField
