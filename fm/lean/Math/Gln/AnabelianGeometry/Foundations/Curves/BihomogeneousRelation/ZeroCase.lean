import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.ValueOfZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem e2Zero_holds : PadicSections.G.E2Zero := by
  intro k K₁ _ _ _ _ _ D hy hbot
  have hHH : ∀ h ∈ D.HH, h = 0 := by
    intro h hh
    have h1 : h ∈ DenominatorSaturationIdeal D := by
      apply Ideal.mem_iSup_of_mem 0
      rw [Submodule.mem_colon]
      intro x hx
      rw [pow_zero, Ideal.span_singleton_one] at hx
      rw [smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ x (Ideal.subset_span hh)
    rw [hbot] at h1
    exact (Submodule.mem_bot _).mp h1
  have hred0 : ∀ P, ∀ h ∈ D.RegularFormsAtPlace P, D.red P h = 0 := by
    intro P h hh
    have hr := hy.RegularForms_reduction P h hh
    have h0 : h = 0 := hHH h (hy.RegularForms_subset P hh)
    ext d
    have := hr d
    have hc : h.coeff d = 0 := by rw [h0, CompatibilityTheory.MvPolynomial.coeff_zero]
    rw [hc] at this
    rw [CompatibilityTheory.MvPolynomial.coeff_zero]
    exact value_eq_zero_of_vValAt_zero P _ this
  obtain ⟨P, hPnet, hPnot⟩ := (hy.net.sdiff (hy.cut.union hy.evaluation_property)).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hPnot
  obtain ⟨hPcut, hPev⟩ := hPnot
  have hp : D.De * D.reducedPolynomial P ≠ 0 := mul_ne_zero hy.Poly_ne_zero₂ hPev.2
  have : ∃ s, MvPolynomial.eval s (D.De * D.reducedPolynomial P) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hp
    apply MvPolynomial.funext
    intro x
    rw [hc x, map_zero]
  obtain ⟨s, hs⟩ := this
  rw [map_mul] at hs
  have hs1 : MvPolynomial.eval s D.De ≠ 0 := left_ne_zero_of_mul hs
  have hs2 : MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 := right_ne_zero_of_mul hs
  have hR := hy.red_of_eval_ne_zero s hs1
  have hSi : D.Si P s s := by
    rw [hPcut s s hR hR hs2]
    intro h hh
    rw [hred0 P h hh, map_zero]
  exact hPnet.1 s hR hSi

end G
end PadicSections

end
