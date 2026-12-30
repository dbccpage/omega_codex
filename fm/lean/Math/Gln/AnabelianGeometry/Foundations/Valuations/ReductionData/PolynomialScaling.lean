import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

open Finset Polynomial

open IntermediateField.algebraAdjoinAdjoin in
theorem GrdDataExIncC_alg {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (z : L)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k₁ {z}) L) (y : L) :
    ∃ (N : ℕ) (P : ℕ → Polynomial k₁), ∑ i ∈ range (N + 1), aeval z (P i) * y ^ i = 0 ∧
      ∃ i, i ≤ N ∧ P i ≠ 0 := by
  classical
  have hK : IsAlgebraic (IntermediateField.adjoin k₁ {z}) y := Algebra.IsAlgebraic.isAlgebraic y
  have hA : IsAlgebraic (Algebra.adjoin k₁ {z}) y :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k₁ {z}) (IntermediateField.adjoin k₁ {z}) L).2 hK
  obtain ⟨p, hp0, hpy⟩ := hA
  have hmem : ∀ i, ((p.coeff i : Algebra.adjoin k₁ {z}) : L) ∈ (aeval z : k₁[X] →ₐ[k₁] L).range := by
    intro i
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact (p.coeff i).2
  choose P hP using fun i => (hmem i)
  refine ⟨p.natDegree, P, ?_, ⟨p.natDegree, le_rfl, ?_⟩⟩
  · rw [aeval_eq_sum_range] at hpy
    rw [← hpy]
    refine sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def]
    exact congrArg (· * y ^ i) (hP i)
  · intro h0
    have := hP p.natDegree
    rw [h0, map_zero] at this
    have hl : p.leadingCoeff = 0 := Subtype.ext this.symm
    exact hp0 (leadingCoeff_eq_zero.1 hl)

theorem GrdDataExIncC_scale {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) (N : ℕ)
    (P : ℕ → Polynomial k₁) (hne : ∃ i, i ≤ N ∧ P i ≠ 0) :
    ∃ c : k₁, (∀ i, i ≤ N → ∀ n, (C c * P i).coeff n ∈ O) ∧
      ∃ i, i ≤ N ∧ ∃ n, O.valuation ((C c * P i).coeff n) = 1 := by
  classical
  set D := (range (N + 1)).sup fun i => (P i).natDegree
  set S := range (N + 1) ×ˢ range (D + 1)
  have hS : S.Nonempty := ⟨(0, 0), by simp [S]⟩
  obtain ⟨⟨i0, n0⟩, hmS, hmax⟩ := exists_max_image S (fun q => O.valuation ((P q.1).coeff q.2)) hS
  obtain ⟨i1, hi1, hP1⟩ := hne
  have hD1 : (P i1).natDegree ≤ D := le_sup (f := fun i => (P i).natDegree) (mem_range.2 (Nat.lt_succ_of_le hi1))
  have hm0 : (P i0).coeff n0 ≠ 0 := by
    intro h
    have h1 := hmax (i1, (P i1).natDegree) (by simp [S]; omega)
    simp only [h, map_zero] at h1
    rw [le_zero_iff, Valuation.zero_iff] at h1
    exact hP1 (leadingCoeff_eq_zero.1 h1)
  have hv0 : 0 < O.valuation ((P i0).coeff n0) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hm0
  refine ⟨((P i0).coeff n0)⁻¹, ?_, ⟨i0, ?_, n0, ?_⟩⟩
  · intro i hi n
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hn : n ≤ D
    · have h1 := hmax (i, n) (by simp [S]; omega)
      simp only at h1
      calc (O.valuation ((P i0).coeff n0))⁻¹ * O.valuation ((P i).coeff n)
          ≤ (O.valuation ((P i0).coeff n0))⁻¹ * O.valuation ((P i0).coeff n0) := by gcongr
        _ = 1 := inv_mul_cancel₀ hv0.ne'
    · have hDi : (P i).natDegree ≤ D :=
        le_sup (f := fun i => (P i).natDegree) (mem_range.2 (Nat.lt_succ_of_le hi))
      rw [coeff_eq_zero_of_natDegree_lt (p := P i) (n := n) (by omega), map_zero, mul_zero]
      exact zero_le
  · have := (mem_product.1 hmS).1
    simpa [Nat.lt_succ_iff] using this
  · rw [coeff_C_mul, inv_mul_cancel₀ hm0, map_one]

end G
end PadicSections
