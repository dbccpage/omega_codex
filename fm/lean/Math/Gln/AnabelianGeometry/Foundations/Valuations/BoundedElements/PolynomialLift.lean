import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.BoundedCoefficients

noncomputable section

namespace PadicSections.G.IntegralPowerLifting

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.IntegralOfValuationBound PadicSections.G.ValuationBoundedElements PadicSections.G.ValuationBoundedPolynomials PadicSections.G.MinpolyDegreeBoundStatements
open Polynomial

variable {p d : ℕ} {k : Type} [Field k] [Algebra (MvRatFuncZMod p d) k]

theorem boundedElement_pow {E : ℕ} {y : k} (hy : Bd p d k E y) (n : ℕ) : Bd p d k (n * E) (y ^ n) := by
  induction n with
  | zero => simpa using valuation_bounded_one (p := p) (d := d) (k := k) 0
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact boundedElement_mul ih hy

theorem exists_algebraMap_eq_of_bounded [Fact p.Prime] {E : ℕ} (c : MvRatFuncZMod p d) (hc : Bd p d k E (algebraMap (MvRatFuncZMod p d) k c)) :
    ∃ a : Ap p d, algebraMap (Ap p d) (MvRatFuncZMod p d) a = c := by
  obtain ⟨q, hqm, hq⟩ := isIntegralElem_of_bounded p d k E _ hc
  have hi : IsIntegral (Ap p d) c := by
    refine ⟨q, hqm, ?_⟩
    apply (algebraMap (MvRatFuncZMod p d) k).injective
    rw [map_zero, Polynomial.hom_eval₂]
    exact hq
  exact IsIntegrallyClosed.isIntegral_iff.mp hi

theorem exists_polynomial_map_eq_of_coeff_mem [Fact p.Prime] (P : (MvRatFuncZMod p d)[X])
    (h : ∀ j, ∃ a : Ap p d, algebraMap (Ap p d) (MvRatFuncZMod p d) a = P.coeff j) :
    ∃ Q : (Ap p d)[X], Q.map (algebraMap (Ap p d) (MvRatFuncZMod p d)) = P := by
  have : P ∈ Polynomial.lifts (algebraMap (Ap p d) (MvRatFuncZMod p d)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro j; exact h j
  exact (Polynomial.mem_lifts P).mp this

end PadicSections.G.IntegralPowerLifting
