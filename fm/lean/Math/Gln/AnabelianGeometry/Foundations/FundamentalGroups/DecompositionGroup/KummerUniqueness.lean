import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.Kummer

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem kummerValuationExtensionUnique_holds : KummerValuationExtensionUnique := by
  intro L M _ _ _ Ot l hl y f hf hyf hirr W1 W2 h1 h2 z hz
  set g : Polynomial L := X ^ l - C f
  have hg : g.Monic := monic_X_pow_sub_C _ hl.ne_zero
  have hgy : aeval y g = 0 := by simp [g, hyf]
  have hint : IsIntegral L y := ⟨g, hg, hgy⟩
  have hz' : z ∈ Algebra.adjoin L ({y} : Set M) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]; exact hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨p, rfl⟩ := hz'
  have hgd : g.natDegree = l := natDegree_X_pow_sub_C
  have hg1 : g ≠ 1 := by
    intro h; rw [h, natDegree_one] at hgd; exact hl.ne_zero hgd.symm
  have hq := natDegree_modByMonic_lt p hg hg1
  rw [hgd] at hq
  have e : (aeval y) p = aeval y (p %ₘ g) := (aeval_modByMonic_eq_self_of_root hgy).symm
  show aeval y p ∈ W1 ↔ aeval y p ∈ W2
  rw [e, KummerValuationUniqueness.crit h1 hl hf hyf hirr _ hq, KummerValuationUniqueness.crit h2 hl hf hyf hirr _ hq]

end G
end PadicSections
