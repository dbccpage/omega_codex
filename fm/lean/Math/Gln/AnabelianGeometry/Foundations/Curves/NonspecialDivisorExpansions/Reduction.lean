import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.RegularityCriterion

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem hMod_holds : ColumnsIndependentModVars := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD μ hμ
  obtain ⟨hinj, hBeq, hunif, hgbL, -, hind, hser⟩ := hD
  have hco : ∀ j, ∀ s < p, ∑ r, μ r * a r j s = 0 := by
    intro j s hs
    simpa [constantCoeff_expansion_entry] using hμ (j, ⟨s, hs⟩)
  set f : F := ∑ r, μ r • gb r with hf
  have hf' : f = ∑ r, algebraMap k F (μ r) * gb r := by
    simp only [hf, Algebra.smul_def]
  have hfL : f ∈ LSp ((p : ℤ) • B) :=
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hgbL r)
  have hfI := mem_riemannRochSpace_iff_inL₃.1 hfL
  have hreg : ∀ j, (b j).1.valuation f ≤ 1 := by
    intro j
    set u := t - algebraMap k F (c j)
    have hs := seriesExpansion_sum Finset.univ (V := b j) (u := u) (fun r => u ^ p * gb r)
      (fun r => a r j) μ (fun r => hser r j)
    have e : ∑ r, algebraMap k F (μ r) * (u ^ p * gb r) = u ^ p * f := by
      rw [hf', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at hs
    exact valuation_le_one_of_expansion_coeff_eq_zero p (hunif j) hs (hco j)
  have h0 : InL (0 : HDiv k F) f := by
    intro V t' ht'
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    by_cases hV : ∃ j, b j = V
    · obtain ⟨j, rfl⟩ := hV; exact hreg j
    · push Not at hV
      have hBV : B V = 0 := by
        classical
        rw [hBeq]; simp [DivisorOfPlaces, Finsupp.finsetSum_apply, hV]
      have := hfI V t' ht'
      simpa [hBV] using this
  have h01 : InL (0 : HDiv k F) (1 : F) := by
    intro V t' ht'; simp
  have hfB : f ∈ LSp B := mem_riemannRochSpace_iff_inL₃.2 (inL_mono_divisor₂ hB.1 h0)
  have h1B : (1 : F) ∈ LSp B := mem_riemannRochSpace_iff_inL₃.2 (inL_mono_divisor₂ hB.1 h01)
  have hne : (⟨1, h1B⟩ : LSp B) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c0, hc0⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hB.2.2.2.2 ⟨f, hfB⟩
  have hfc : f = algebraMap k F c0 := by
    have := congrArg Subtype.val hc0
    simp only [Submodule.coe_smul] at this
    rw [← this, Algebra.algebraMap_eq_smul_one]
  exact hind μ c0 (by rw [← hf]; exact hfc)

end G
end PadicSections

end
