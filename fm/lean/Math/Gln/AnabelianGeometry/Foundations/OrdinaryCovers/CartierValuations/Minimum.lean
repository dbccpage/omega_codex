import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem frobeniusTermOrderGeImplication_holds (q : ℕ) : FrobeniusTermOrderGeImplication.{u} q := by
  intro hD k F _ _ _ _ _ hq hF V t ht g n hS
  classical
  have htne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hpos : 0 < V.1.valuation t := zero_lt_iff.2 htne
  have hval : ∀ j : Fin q, V.1.valuation (g j ^ q * t ^ (j : ℕ)) ≠ 0 →
      ∃ a : ℤ, V.1.valuation (g j ^ q * t ^ (j : ℕ)) = V.1.valuation t ^ (a * q + (j : ℕ)) := by
    intro j hj
    have hg : g j ≠ 0 := by
      intro h0
      apply hj
      rw [h0, zero_pow hq.ne_zero, zero_mul, map_zero]
    obtain ⟨a, ha⟩ := hD k F hq hF V t ht (g j) hg
    refine ⟨a, ?_⟩
    rw [map_mul, map_pow, map_pow, ha, zpow_add₀ htne, zpow_mul]
    simp only [zpow_natCast]
  have hdist : ∀ i j : Fin q, V.1.valuation (g i ^ q * t ^ (i : ℕ)) ≠ 0 →
      V.1.valuation (g i ^ q * t ^ (i : ℕ)) = V.1.valuation (g j ^ q * t ^ (j : ℕ)) → i = j := by
    intro i j hi hij
    have hj : V.1.valuation (g j ^ q * t ^ (j : ℕ)) ≠ 0 := by rw [← hij]; exact hi
    obtain ⟨a, ha⟩ := hval i hi
    obtain ⟨b, hb⟩ := hval j hj
    rw [ha, hb] at hij
    have he : a * (q : ℤ) + ((i : ℕ) : ℤ) = b * (q : ℤ) + ((j : ℕ) : ℤ) :=
      zpow_right_injective₀ hpos ht.1.ne hij
    have hq0 : (0 : ℤ) ≤ q := by positivity
    have hi' : ((i : ℕ) : ℤ) < q := by exact_mod_cast i.isLt
    have hj' : ((j : ℕ) : ℤ) < q := by exact_mod_cast j.isLt
    have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
    rcases lt_trichotomy a b with hab | hab | hab
    · have h2 : (a + 1) * (q : ℤ) ≤ b * q := mul_le_mul_of_nonneg_right (by omega) hq0
      nlinarith
    · subst hab
      ext
      have h3 : ((i : ℕ) : ℤ) = (j : ℕ) := by linarith
      exact_mod_cast h3
    · have h2 : (b + 1) * (q : ℤ) ≤ a * q := mul_le_mul_of_nonneg_right (by omega) hq0
      nlinarith
  intro j
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin q => V.1.valuation (g i ^ q * t ^ (i : ℕ))) ⟨j, Finset.mem_univ _⟩
  by_cases hm0 : V.1.valuation (g m ^ q * t ^ (m : ℕ)) = 0
  · have h4 := hm j (Finset.mem_univ _)
    rw [hm0] at h4
    exact h4.trans zero_le
  · have hsum : V.1.valuation (∑ i : Fin q, g i ^ q * t ^ (i : ℕ)) =
        V.1.valuation (g m ^ q * t ^ (m : ℕ)) := by
      apply Valuation.map_sum_eq_of_lt _ (Finset.mem_univ m)
      intro i hi
      have hne : i ≠ m := by simpa using hi
      refine lt_of_le_of_ne (hm i (Finset.mem_univ _)) (fun h => hne (hdist i m ?_ h))
      rw [h]
      exact hm0
    have h5 := hm j (Finset.mem_univ _)
    rw [← hsum] at h5
    exact h5.trans hS

end Z
end PadicSections
