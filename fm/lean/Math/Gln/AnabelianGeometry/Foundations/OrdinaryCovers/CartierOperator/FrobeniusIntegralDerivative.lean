import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem derivIntegralOfIntegralImplication_holds (q : ℕ) : DerivIntegralOfIntegralImplication.{u} q := by
  intro hF hD hM k F _ _ _ _ _ hq hfun V t ht h hh
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  obtain ⟨g, hg⟩ := hF k F hq hfun V t ht h
  by_cases ht0 : t = 0
  · refine ⟨0, ?_, by simp⟩
    rw [hg, DlogFrobeniusDerivation.dd_frobenius_decomposition, ht0]
    simp
  have hγ0 : 0 < V.1.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0)
  have hγ1 : V.1.valuation t < 1 := ht.1
  have hmin := hM k F hq hfun V t ht g 0 (by rw [← hg, zpow_zero]; exact hh)
  refine ⟨_, by rw [hg, DlogFrobeniusDerivation.dd_frobenius_decomposition], ?_⟩
  apply Valuation.map_sum_le
  intro j _
  rw [map_mul, map_mul]
  have hjc : V.1.valuation ((j : ℕ) : F) ≤ 1 := by
    rw [← map_natCast (algebraMap k F)]
    exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  by_cases hj0 : (j : ℕ) = 0
  · simp [hj0]
  by_cases hg0 : g j = 0
  · simp [hg0, hq.ne_zero]
  obtain ⟨j', hj'⟩ : ∃ j', (j : ℕ) = j' + 1 := ⟨(j : ℕ) - 1, by omega⟩
  obtain ⟨a, ha⟩ := hD k F hq hfun V t ht (g j) hg0
  have h1 := hmin j
  rw [map_mul, map_pow, map_pow, ha, zpow_zero, hj'] at h1
  rw [map_pow, map_pow, ha, hj', Nat.add_sub_cancel]
  set γ := V.1.valuation t
  have e1 : (γ ^ a) ^ q * γ ^ (j' + 1) = γ ^ (a * q + j' + 1 : ℤ) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hγ0.ne']
    congr 1; push_cast; ring
  have e2 : (γ ^ a) ^ q * γ ^ j' = γ ^ (a * q + j' : ℤ) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hγ0.ne']
  rw [e1, zpow_le_one_iff_right_of_lt_one₀ hγ0 hγ1] at h1
  have hjq : j' + 1 < q := by have := j.isLt; omega
  have ha0 : 0 ≤ a := by
    by_contra hneg
    have ha1 : a ≤ -1 := by omega
    have : a * (q : ℤ) ≤ -1 * q := mul_le_mul_of_nonneg_right ha1 (by positivity)
    have : (j' : ℤ) + 1 < q := by exact_mod_cast hjq
    linarith
  rw [mul_assoc, e2]
  refine mul_le_one' (by rw [← hj']; exact hjc) ((zpow_le_one_iff_right_of_lt_one₀ hγ0 hγ1).2 ?_)
  positivity

end Z
end PadicSections
