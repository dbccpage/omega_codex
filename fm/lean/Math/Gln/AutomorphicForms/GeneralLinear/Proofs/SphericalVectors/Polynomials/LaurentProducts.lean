import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.LaurentPolynomials

open Polynomial Filter
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.LaurentPolynomialProducts
open GeneralLinearForms.SphericalVectors GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.RationalSeriesExtension

variable {n : ℕ}

theorem lp_prod {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) (h : ∀ i ∈ s, LPf (f i)) :
    LPf fun β => ∏ i ∈ s, f i β := by
  induction s using Finset.induction_on with
  | empty => simpa using lp_const (n := n) 1
  | insert a s ha ih =>
    have := lp_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert ha] using this

theorem lp_quot (Q : ℂ) (i j : Fin n) : LPf fun β : Fin n → ℂ => β i / (Q * β j) := by
  refine ⟨MvPolynomial.C Q⁻¹ * MvPolynomial.X i * ∏ k ∈ Finset.univ.erase j, MvPolynomial.X k, 1, fun β hβ => ?_⟩
  have hj : β j ≠ 0 := hβ j
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ β (Finset.mem_univ j)]
  simp only [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [div_eq_mul_inv, mul_inv]
  field_simp

theorem main : PositiveRootProductIsLaurent := by
  intro n Q K₀
  refine lp_mul (lp_const K₀) ?_
  unfold PositiveRootProduct
  exact lp_prod _ _ fun i _ => lp_prod _ _ fun j _ => lp_sub (lp_const 1) (lp_quot Q i j)

end GeneralLinearForms.Proofs₂.LaurentPolynomialProducts
