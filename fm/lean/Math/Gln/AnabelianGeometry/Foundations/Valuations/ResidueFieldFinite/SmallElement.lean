import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open B Polynomial

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_mem_ne_zero_valuation_lt_one (V : HPlace ka K) (L : IntermediateField ka K)
    (halg : Algebra.IsAlgebraic L K) :
    ∃ z ∈ L, z ≠ 0 ∧ V.1.valuation z < 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hone : ∀ c : L, c ≠ 0 → V.1.valuation (c : K) = 1 := by
    intro c hc
    have hc' : (c : K) ≠ 0 := fun h => hc (Subtype.ext h)
    have h1 := hcon c c.2 hc'
    have h2 := hcon (c : K)⁻¹ (inv_mem c.2) (inv_ne_zero hc')
    have e : V.1.valuation (c : K) * V.1.valuation (c : K)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    have h3 : V.1.valuation (c : K) ≤ 1 := by
      calc V.1.valuation (c : K) = V.1.valuation (c : K) * 1 := (mul_one _).symm
        _ ≤ V.1.valuation (c : K) * V.1.valuation (c : K)⁻¹ := by gcongr
        _ = 1 := e
    exact le_antisymm h3 h1
  obtain ⟨a, ha⟩ : ∃ a : K, a ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun a _ => h a)
  have ha1 : 1 < V.1.valuation a := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact ha
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have hb0 : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have hbm : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ha1
  have hvb0 : 0 < V.1.valuation a⁻¹ := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hb0
  obtain ⟨p, hp0, hpb⟩ := halg.isAlgebraic a⁻¹
  have hj : p.coeff p.natTrailingDegree ≠ 0 := trailingCoeff_nonzero_iff_nonzero.2 hp0
  let f : ℕ → K := fun i => ((p.coeff i : L) : K) * a⁻¹ ^ i
  have hsum : aeval a⁻¹ p = ∑ i ∈ Finset.range (p.natDegree + 1), f i := by
    rw [aeval_eq_sum_range]
    simp [f, Algebra.smul_def]
  have hjmem : p.natTrailingDegree ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (natTrailingDegree_le_natDegree p))
  have hfj : V.1.valuation (f p.natTrailingDegree) = V.1.valuation a⁻¹ ^ p.natTrailingDegree := by
    simp only [f, map_mul, map_pow, hone _ hj, one_mul]
  have hrest : V.1.valuation (∑ i ∈ (Finset.range (p.natDegree + 1)).erase p.natTrailingDegree, f i)
      < V.1.valuation (f p.natTrailingDegree) := by
    rw [hfj]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hvb0.ne') fun i hi => ?_
    by_cases hci : p.coeff i = 0
    · simp only [f, hci, ZeroMemClass.coe_zero, zero_mul, map_zero]
      exact pow_pos hvb0 _
    · have hij : p.natTrailingDegree < i :=
        lt_of_le_of_ne (natTrailingDegree_le_of_ne_zero hci) (Finset.ne_of_mem_erase hi).symm
      simp only [f, map_mul, map_pow, hone _ hci, one_mul]
      exact pow_lt_pow_right_of_lt_one₀ hvb0 hbm hij
  rw [hsum, ← Finset.sum_erase_add _ _ hjmem] at hpb
  have := Valuation.map_add_eq_of_lt_right _ hrest
  rw [hpb, map_zero, hfj] at this
  exact (pow_ne_zero _ hvb0.ne') this.symm

end G
end PadicSections
