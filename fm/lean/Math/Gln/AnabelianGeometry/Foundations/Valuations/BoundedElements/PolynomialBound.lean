import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.PolynomialLift

noncomputable section

namespace PadicSections.G.ValuationBoundMvPolynomial

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.ValuationBoundedElements PadicSections.G.IntegralPowerLifting

variable {p d : ℕ} {k : Type} [Field k] [Algebra (MvRatFuncZMod p d) k]

theorem boundedElement_prod {ι' : Type} (s : Finset ι') (E : ι' → ℕ) (f : ι' → k)
    (h : ∀ i ∈ s, Bd p d k (E i) (f i)) : Bd p d k (∑ i ∈ s, E i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_bounded_one (p := p) (d := d) (k := k) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact boundedElement_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_bounded_X [Fact p.Prime] (j : Fin d) : Bd p d k 1 (mvPolynomialToExtensionField p d k (MvPolynomial.X j)) := by
  rw [bounded_iff_valuation_le_pow]
  intro w
  have hm : mvPolynomialToExtensionField p d k (MvPolynomial.X j) ^ 1 ∈ standardBoundingSet p d k 1 := by
    classical
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem
      (fun j => mvPolynomialToExtensionField p d k (MvPolynomial.X j) ^ 1) (Finset.mem_univ j))
  have h2 : w.valuation (mvPolynomialToExtensionField p d k (MvPolynomial.X j) ^ 1) ≤ mu p d k w :=
    Finset.le_sup' w.valuation hm
  simpa only [pow_one] using h2

theorem valuation_bounded_C [Fact p.Prime] (c : ZMod p) : Bd p d k 0 (mvPolynomialToExtensionField p d k (MvPolynomial.C c)) := by
  rw [bounded_iff_valuation_le_pow]
  intro w
  rw [pow_zero]
  have : mvPolynomialToExtensionField p d k (MvPolynomial.C c) = ((c.val : ℕ) : k) := by
    rw [← map_natCast (mvPolynomialToExtensionField p d k), ← map_natCast (MvPolynomial.C (σ := Fin d)), ZMod.natCast_zmod_val]
  rw [this, ValuationSubring.valuation_le_one_iff]
  exact natCast_mem w.toSubring c.val

theorem boundedElement_totalDegree [Fact p.Prime] (a : Ap p d) : Bd p d k a.totalDegree (mvPolynomialToExtensionField p d k a) := by
  classical
  set D := a.totalDegree with hD
  rw [MvPolynomial.as_sum a, map_sum]
  refine boundedElement_sum _ _ _ fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have h1 : Bd p d k (0 + ∑ j ∈ e.support, e j * 1)
      (mvPolynomialToExtensionField p d k (MvPolynomial.C (a.coeff e)) *
        ∏ j ∈ e.support, mvPolynomialToExtensionField p d k (MvPolynomial.X j ^ e j)) :=
    boundedElement_mul (valuation_bounded_C _) (boundedElement_prod _ _ _ fun j _ => by
      rw [map_pow]; exact boundedElement_pow (valuation_bounded_X j) (e j))
  refine boundedElement_mono ?_ h1
  have := MvPolynomial.le_totalDegree he
  rw [← hD] at this
  simpa [Finsupp.sum] using this

end PadicSections.G.ValuationBoundMvPolynomial
