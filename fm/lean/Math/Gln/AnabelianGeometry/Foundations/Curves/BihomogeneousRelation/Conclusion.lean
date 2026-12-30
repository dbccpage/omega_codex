import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.VanishingAtPoint

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem relationOfMemSaturation_holds : RelationOfMemSaturation := by
  intro k K₁ _ _ _ _ hF D hD q hq hm
  obtain ⟨N, n, a, h, hh, heq⟩ := exists_combination_of_mem_denominatorSaturationIdeal D hm
  refine ⟨q, hq, ?_⟩
  have hfin : ((⋃ i, {P : HPlace k K₁ | h i ∉ D.RegularFormsAtPlace P}) ∪
      (⋃ i, {P : HPlace k K₁ | ¬ ∀ d, P.1.valuation ((a i).coeff d) ≤ 1}) ∪
      {P : HPlace k K₁ | ¬ (E2RedAt P D.ev (D.reducedPolynomial P) ∧ D.reducedPolynomial P ≠ 0)} ∪
      {P : HPlace k K₁ | ¬ ∀ s s', D.Red s → D.Red s' → MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 →
        (D.Si P s s' ↔ ∀ h ∈ D.RegularFormsAtPlace P, MvPolynomial.eval (Sum.elim s s') (D.red P h) = 0)}).Finite :=
    (((Set.finite_iUnion fun i => hD.RegularForms_cofinite _ (hh i)).union
      (Set.finite_iUnion fun i => finite_places_coeff_not_integral hF (a i))).union hD.evaluation_property).union hD.cut
  refine hfin.subset ?_
  intro P hP
  by_contra hc
  apply hP
  have hn1 : ∀ i, h i ∈ D.RegularFormsAtPlace P := fun i => by
    by_contra hx
    exact hc (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i, hx⟩))))
  have hn2 : ∀ i d, P.1.valuation ((a i).coeff d) ≤ 1 := fun i d => by
    by_contra hx
    exact hc (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, fun hall => hx (hall d)⟩))))
  have hn3 : E2RedAt P D.ev (D.reducedPolynomial P) := by
    by_contra hx
    exact hc (Or.inl (Or.inr (fun hab => hx hab.1)))
  have hn4 : ∀ s s', D.Red s → D.Red s' → MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 →
      (D.Si P s s' ↔ ∀ h ∈ D.RegularFormsAtPlace P, MvPolynomial.eval (Sum.elim s s') (D.red P h) = 0) := by
    by_contra hx
    exact hc (Or.inr hx)
  intro s s' hs hs' hDe hDe' hevs hSi
  exact eval_sum_elim_eq_zero_at_place D hD P q N n a h heq hn1 hn2 hn3 hn4 s s' hs hs' hDe hDe' hevs hSi

end G
end PadicSections

end
