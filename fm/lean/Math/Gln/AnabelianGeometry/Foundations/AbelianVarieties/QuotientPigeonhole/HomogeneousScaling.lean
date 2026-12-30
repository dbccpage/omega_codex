import Mathlib

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

theorem aeval_const_mul_of_isHomogeneous {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    {r D : ℕ} (G : MvPolynomial (Fin r) L) (v : Fin r → Ω) (c : Ω) (hG : G.IsHomogeneous D) :
    MvPolynomial.aeval (fun q => c * v q) G = c ^ D * MvPolynomial.aeval v G := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

end PadicSections.G.ZarhinThetaJacobians
