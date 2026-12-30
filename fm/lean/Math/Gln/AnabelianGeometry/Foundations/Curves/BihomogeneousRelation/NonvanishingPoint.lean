import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.PlaceAndSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.ValueOfZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem exists_eval_ne_zero_fin_three {k : Type} [Field k] [Infinite k] (p : MvPolynomial (Fin 3) k)
    (hp : p ≠ 0) : ∃ s : Fin 3 → k, MvPolynomial.eval s p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by simpa using h x)

theorem e2SomeNe_holds : PadicSections.G.E2SomeNe := by
  intro k K₁ _ _ _ _ _ D hy
  by_contra hall
  push Not at hall
  have hinf := (hy.net.sdiff hy.cut).sdiff hy.evaluation_property
  obtain ⟨P, ⟨⟨hnet, hcut⟩, hev⟩⟩ := hinf.nonempty
  simp only [Set.mem_ofPred_eq, not_not] at hcut hev hnet
  have hp : D.De * D.reducedPolynomial P ≠ 0 := mul_ne_zero hy.Poly_ne_zero₂ hev.2
  obtain ⟨s, hs⟩ := exists_eval_ne_zero_fin_three _ hp
  rw [map_mul] at hs
  have hs1 : MvPolynomial.eval s D.De ≠ 0 := left_ne_zero_of_mul hs
  have hs2 : MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 := right_ne_zero_of_mul hs
  have hR := hy.red_of_eval_ne_zero s hs1
  apply hnet.1 s hR
  rw [hcut s s hR hR hs2]
  intro h hh
  have h0 : h = 0 := hall h (hy.RegularForms_subset P hh)
  subst h0
  have hz : D.red P 0 = 0 := by
    ext d
    have := hy.RegularForms_reduction P 0 hh d
    rw [CompatibilityTheory.MvPolynomial.coeff_zero] at this
    simpa using value_eq_zero_of_vValAt_zero P _ this
  rw [hz, map_zero]

end G
end PadicSections

end
