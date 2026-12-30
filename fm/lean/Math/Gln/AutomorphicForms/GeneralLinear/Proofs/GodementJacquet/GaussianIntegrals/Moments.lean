import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GaussianIntegrals.OneVariable

open MeasureTheory Set Complex
open scoped Real

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GaussianMomentIntegrals

theorem main : St_gm := by
  intro ι _ R ε u hu
  have key : ∀ b : ι → ℝ, MvPolynomial.eval (fun x => (b x : ℂ)) R * ∏ x, ((SignType.sign (b x) : ℝ) : ℂ) ^ ε x *
      exp ((u x - 1) * Real.log |b x|) * Real.exp (-Real.pi * b x ^ 2) =
      ∑ J ∈ R.support, R.coeff J * ∏ x, fo (J x) (ε x) (u x) (b x) := by
    intro b
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall key)]
  rw [integral_finsetSum _ fun J _ =>
    (Integrable.fintype_prod fun x => (one_var (J x) (ε x) (u x) (hu x)).1).const_mul _]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod]
  congr 1
  exact Finset.prod_congr rfl fun x _ => (one_var (J x) (ε x) (u x) (hu x)).2

end GeneralLinearForms.GodementJacquet.GaussianMomentIntegrals
