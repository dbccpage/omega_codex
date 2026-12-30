import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.SaturationCombination

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

theorem eval_sum_elim_eq_zero_at_place (D : E2Data k K₁) (hD : BihomogeneousRelationHypotheses D) (P : HPlace k K₁)
    (q : MvPolynomial (Fin 3 ⊕ Fin 3) k) (N n : ℕ) (a h : Fin n → MvPolynomial (Fin 3 ⊕ Fin 3) K₁)
    (heq : ∑ i, a i * h i = MvPolynomial.map (algebraMap k K₁) q * NetDenominatorProduct D ^ N)
    (hh : ∀ i, h i ∈ D.RegularFormsAtPlace P) (ha : ∀ i d, P.1.valuation ((a i).coeff d) ≤ 1)
    (hev : E2RedAt P D.ev (D.reducedPolynomial P))
    (hcut : ∀ s s', D.Red s → D.Red s' → MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0 →
      (D.Si P s s' ↔ ∀ h ∈ D.RegularFormsAtPlace P, MvPolynomial.eval (Sum.elim s s') (D.red P h) = 0))
    (s s' : Fin 3 → k) (hs : D.Red s) (hs' : D.Red s') (hDe : MvPolynomial.eval s D.De ≠ 0)
    (hDe' : MvPolynomial.eval s' D.De ≠ 0) (hevs : MvPolynomial.eval s (D.reducedPolynomial P) ≠ 0)
    (hSi : D.Si P s s') : MvPolynomial.eval (Sum.elim s s') q = 0 := by
  have hz : ∀ i, MvPolynomial.eval (Sum.elim s s') (D.red P (h i)) = 0 := fun i =>
    (hcut s s' hs hs' hevs).1 hSi _ (hh i)
  have hvh : ∀ i, P.1.valuation
      (MvPolynomial.eval (fun j => algebraMap k K₁ (Sum.elim s s' j)) (h i)) < 1 := by
    intro i
    have h1 := valuation_eval_sub_eval_reduction_lt_one P (Sum.elim s s') (h i) (D.red P (h i)) (hD.RegularForms_reduction P _ (hh i))
    rwa [hz i, map_zero, sub_zero] at h1
  have hR : P.1.valuation (MvPolynomial.eval (fun j => algebraMap k K₁ (Sum.elim s s' j))
      (∑ i, a i * h i)) < 1 := by
    rw [map_sum]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' (valuation_eval_constants_le P (Sum.elim s s') _ (ha i))).trans_lt (hvh i)
  have hv1 : P.1.valuation (MvPolynomial.eval (fun j => algebraMap k K₁ (s j)) D.ev) = 1 := by
    have h1 := valuation_eval_sub_eval_reduction_lt_one P s D.ev (D.reducedPolynomial P) hev
    rw [← hPlace_valuation_algebraMap_eq_one P hevs] at h1 ⊢
    exact Valuation.map_eq_of_sub_lt _ h1
  have hde : P.1.valuation
      (MvPolynomial.eval (fun j => algebraMap k K₁ (Sum.elim s s' j)) (NetDenominatorProduct D)) = 1 := by
    rw [saturation_combination_eval_identity, map_mul, map_mul, hPlace_valuation_algebraMap_eq_one P hDe, hPlace_valuation_algebraMap_eq_one P hDe', hv1,
      one_mul, one_mul]
  by_contra hq
  rw [heq, map_mul, map_pow, eval_algebraMap_map_eq_algebraMap_eval, map_mul, map_pow, hde, one_pow, mul_one,
    hPlace_valuation_algebraMap_eq_one P hq] at hR
  exact lt_irrefl _ hR

end G
end PadicSections

end
