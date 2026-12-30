import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace V

theorem exists_const_valuation_sub_lt_one₄ {L FL : Type} [Field L] [Field FL] [Algebra L FL] (V : B.HPlace L FL)
    (hV : V.deg = 1) {u : FL} (hu : u ∈ V.1) : ∃ c : L, V.1.valuation (u - algebraMap L FL c) < 1 := by
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have h1 : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    change V.1.valuation 1 < 1 at h
    rw [map_one] at h
    exact lt_irrefl _ h
  have hQ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hV
  obtain ⟨c, hc⟩ := hQ (Submodule.Quotient.mk ⟨u, hu⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hc
  change V.1.valuation (u - c • 1) < 1 at hc
  rwa [Algebra.smul_def, mul_one] at hc

theorem valuation_lt_one_iff_inv_not_mem₁₂ {K : Type} [Field K] (A : ValuationSubring K) {y : K} (hy : y ≠ 0) :
    A.valuation y < 1 ↔ y⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hy), inv_inv]

theorem valuation_algebraMap_lt_one_of_comap {FL F : Type} [Field FL] [Field F] [Algebra FL F] {V : ValuationSubring FL}
    {V₁ : ValuationSubring F} (htr : ∀ a, algebraMap FL F a ∈ V₁ ↔ a ∈ V) {a : FL}
    (ha : V.valuation a < 1) : V₁.valuation (algebraMap FL F a) < 1 := by
  by_cases h0 : a = 0
  · rw [h0, map_zero, map_zero]
    exact zero_lt_one
  rw [valuation_lt_one_iff_inv_not_mem₁₂ _ ((map_ne_zero _).2 h0), ← map_inv₀, htr, ← valuation_lt_one_iff_inv_not_mem₁₂ _ h0]
  exact ha

section Main
variable {L Om FL F : Type} [Field L] [Field Om] [Field FL] [Field F] [Algebra L Om] [Algebra L FL]
  [Algebra Om F] [Algebra FL F]

theorem mem_place_of_sum_const_mul_mem
    (hag : ∀ c : L, algebraMap FL F (algebraMap L FL c) = algebraMap Om F (algebraMap L Om c))
    {ι : Type} {b : ι → Om} (hb : LinearIndependent L b) (V : B.HPlace L FL) (hV : V.deg = 1)
    {V₁ : ValuationSubring F} (hc : ∀ c, algebraMap Om F c ∈ V₁)
    (htr : ∀ a, algebraMap FL F a ∈ V₁ ↔ a ∈ V.1) (s : Finset ι) (A : ι → FL)
    (hx : (∑ i ∈ s, algebraMap Om F (b i) * algebraMap FL F (A i)) ∈ V₁) : ∀ i ∈ s, A i ∈ V.1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀, hA⟩ := hcon
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => V.1.valuation (A i)) ⟨i₀, hi₀⟩
  have hAj : A j ∉ V.1 := by
    intro h
    apply hA
    rw [← V.1.valuation_le_one_iff] at h ⊢
    exact (hmax i₀ hi₀).trans h
  have hAj0 : A j ≠ 0 := fun h => hAj (h ▸ V.1.zero_mem)
  have hpos : 0 < V.1.valuation (A j) := zero_lt_iff.2 ((map_ne_zero _).2 hAj0)
  have hu : ∀ i ∈ s, A i / A j ∈ V.1 := by
    intro i hi
    rw [← V.1.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ hpos).2 (hmax i hi)
  have hres : ∀ i ∈ s, ∃ c : L, V.1.valuation (A i / A j - algebraMap L FL c) < 1 :=
    fun i hi => exists_const_valuation_sub_lt_one₄ V hV (hu i hi)
  choose! lam hlam using hres
  let d : Om := ∑ i ∈ s, lam i • b i
  have hd : d ≠ 0 := by
    intro hd0
    have h0 := linearIndependent_iff'.1 hb s lam hd0 j hj
    have h := hlam j hj
    rw [h0, map_zero, sub_zero, div_self hAj0, map_one] at h
    exact lt_irrefl _ h
  have key : (∑ i ∈ s, algebraMap Om F (b i) * algebraMap FL F (A i)) * algebraMap FL F (A j)⁻¹ =
      algebraMap Om F d + ∑ i ∈ s, algebraMap Om F (b i) *
        algebraMap FL F (A i / A j - algebraMap L FL (lam i)) := by
    simp only [d, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← hag, map_sub, div_eq_mul_inv, map_mul]
    ring
  have h1 : V₁.valuation (algebraMap Om F d) = 1 := by
    refine le_antisymm ((V₁.valuation_le_one_iff _).2 (hc d)) (not_lt.1 fun h => ?_)
    rw [valuation_lt_one_iff_inv_not_mem₁₂ _ ((map_ne_zero _).2 hd), ← map_inv₀] at h
    exact h (hc _)
  have h2 : V₁.valuation (∑ i ∈ s, algebraMap Om F (b i) *
      algebraMap FL F (A i / A j - algebraMap L FL (lam i))) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((V₁.valuation_le_one_iff _).2 (hc _))).trans_lt
      (valuation_algebraMap_lt_one_of_comap htr (hlam i hi))
  have h3 := Valuation.map_add_eq_of_lt_left V₁.valuation (h1.symm ▸ h2 :
    V₁.valuation (∑ i ∈ s, algebraMap Om F (b i) *
      algebraMap FL F (A i / A j - algebraMap L FL (lam i))) < V₁.valuation (algebraMap Om F d))
  have hinv : V.1.valuation (A j)⁻¹ < 1 := by
    rw [valuation_lt_one_iff_inv_not_mem₁₂ _ (inv_ne_zero hAj0), inv_inv]
    exact hAj
  have h4 : V₁.valuation ((∑ i ∈ s, algebraMap Om F (b i) * algebraMap FL F (A i)) *
      algebraMap FL F (A j)⁻¹) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((V₁.valuation_le_one_iff _).2 hx)).trans_lt (valuation_algebraMap_lt_one_of_comap htr hinv)
  rw [key, h3, h1] at h4
  exact lt_irrefl _ h4

theorem sum_const_mul_mem_of_mem_place {V : B.HPlace L FL} {V₁ : ValuationSubring F}
    (hc : ∀ c, algebraMap Om F c ∈ V₁) (htr : ∀ a, algebraMap FL F a ∈ V₁ ↔ a ∈ V.1)
    {ι : Type} (b : ι → Om) (s : Finset ι) (A : ι → FL) (hA : ∀ i ∈ s, A i ∈ V.1) :
    (∑ i ∈ s, algebraMap Om F (b i) * algebraMap FL F (A i)) ∈ V₁ :=
  V₁.sum_mem fun i hi => V₁.mul_mem _ _ (hc _) ((htr _).2 (hA i hi))

end Main

end V
end PadicSections

end
