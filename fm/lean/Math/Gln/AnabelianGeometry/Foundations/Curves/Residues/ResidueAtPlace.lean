import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Residues.DerivativeCoefficients

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
  {φ : F →ₐ[k] LaurentSeries k}

theorem residue_smul_D_eq_zero_of_regular₂ (hE : IsLaurentExpansionAt V t φ) {r : KaehlerDifferential k F →ₗ[k] k}
    (hres : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h))
    {g h a b : F} (hg : KaehlerDifferential.D k F g = b • KaehlerDifferential.D k F t)
    (hh : KaehlerDifferential.D k F h = a • KaehlerDifferential.D k F t) (ha : a ∈ V.1)
    (hb : b ∈ V.1) : r (g • KaehlerDifferential.D k F h) = 0 := by
  rw [hres]
  unfold LaurentResidueMulDeriv
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  have dh := mul_expansion_coeff_eq_coeff_deriv hE hres hh m
  have dg := mul_expansion_coeff_eq_coeff_deriv hE hres hg (-m)
  push_cast at dg
  rcases le_or_gt m 0 with hm | hm
  · rw [hasNoNegativeCoeff_expansion_of_mem hE ha (m - 1) (by omega)] at dh
    linear_combination ((φ g).coeff (-m)) * dh
  · rw [hasNoNegativeCoeff_expansion_of_mem hE hb (-m - 1) (by omega)] at dg
    linear_combination (-(φ h).coeff m) * dg

theorem residue_smul_D_eq_coeff_mul_of_double_pole (hE : IsLaurentExpansionAt V t φ) {r : KaehlerDifferential k F →ₗ[k] k}
    (hres : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h))
    {g h a b : F} {C : k} (hg : KaehlerDifferential.D k F g = b • KaehlerDifferential.D k F t)
    (hh : KaehlerDifferential.D k F h = a • KaehlerDifferential.D k F t) (ha : a ∈ V.1)
    (hb3 : ∀ j : ℤ, j ≤ -3 → (φ b).coeff j = 0) (hb2 : (φ b).coeff (-2) = -C) :
    r (g • KaehlerDifferential.D k F h) = (φ a).coeff 0 * C := by
  rw [hres]
  unfold LaurentResidueMulDeriv
  rw [finsum_eq_single _ (1 : ℤ)]
  · have dh := mul_expansion_coeff_eq_coeff_deriv hE hres hh 1
    have dg := mul_expansion_coeff_eq_coeff_deriv hE hres hg (-1)
    norm_num at dh dg
    rw [hb2] at dg
    simp only [Int.cast_one, one_mul]
    rw [dh]
    linear_combination (-(φ a).coeff 0) * dg
  · intro m hm1
    have dh := mul_expansion_coeff_eq_coeff_deriv hE hres hh m
    have dg := mul_expansion_coeff_eq_coeff_deriv hE hres hg (-m)
    push_cast at dg
    rcases le_or_gt m 0 with hm | hm
    · rw [hasNoNegativeCoeff_expansion_of_mem hE ha (m - 1) (by omega)] at dh
      linear_combination ((φ g).coeff (-m)) * dh
    · rw [hb3 (-m - 1) (by omega)] at dg
      linear_combination (-(φ h).coeff m) * dg

end
end G
end PadicSections
