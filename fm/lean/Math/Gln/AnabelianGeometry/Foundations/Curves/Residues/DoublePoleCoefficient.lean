import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Residues.DerivativeCoefficients

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
  {φ : F →ₐ[k] LaurentSeries k}

theorem residue_mul_smul_D_of_simple_pole (hE : IsLaurentExpansionAt V t φ) {r : KaehlerDifferential k F →ₗ[k] k}
    (hres : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h))
    {u a : F} (hu : t * u ∈ V.1) (ha : a ∈ V.1) :
    r ((u * a) • KaehlerDifferential.D k F t) = (φ (t * u)).coeff 0 * (φ a).coeff 0 := by
  rw [residue_smul_D_unif_eq_coeff hE hres, ← expansion_coeff_unif_mul_succ hE (u * a) (-1), ← mul_assoc, map_mul φ (t * u) a]
  rw [show (-1 : ℤ) + 1 = 0 by norm_num]
  exact coeff_zero_mul_of_hasNoNegativeCoeff (hasNoNegativeCoeff_expansion_of_mem hE hu) (hasNoNegativeCoeff_expansion_of_mem hE ha)

theorem expansion_coeff_eq_coeff_unif_sq_mul (hE : IsLaurentExpansionAt V t φ) (f : F) (j : ℤ) :
    (φ f).coeff j = (φ (t * (t * f))).coeff (j + 2) := by
  rw [show j + 2 = (j + 1) + 1 by ring, expansion_coeff_unif_mul_succ hE, expansion_coeff_unif_mul_succ hE]

theorem expansion_double_pole_coeff (hE : IsLaurentExpansionAt V t φ) {u a₂ a₁ a₀ : F} (e c : k) (hu : t * u ∈ V.1)
    (h2 : t * a₂ ∈ V.1) (h1 : a₁ ∈ V.1) (h0 : a₀ ∈ V.1) :
    (∀ j : ℤ, j ≤ -3 → (φ (a₂ + e • (u * a₁) - c • (u ^ 2 * a₀))).coeff j = 0) ∧
    (φ (a₂ + e • (u * a₁) - c • (u ^ 2 * a₀))).coeff (-2) =
      -(c * ((φ (t * u)).coeff 0 ^ 2 * (φ a₀).coeff 0)) := by
  have key : t * (t * (a₂ + e • (u * a₁) - c • (u ^ 2 * a₀))) =
      t * (t * a₂) + e • (t * ((t * u) * a₁)) - c • ((t * u) * ((t * u) * a₀)) := by
    simp only [Algebra.smul_def]; ring
  have ht : t ∈ V.1 := (V.1.valuation_le_one_iff t).1 hE.1.1.le
  have hsm : ∀ (z : k) (x : F), x ∈ V.1 → z • x ∈ V.1 := fun z x hx => by
    rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 z) hx
  have hm : t * (t * (a₂ + e • (u * a₁) - c • (u ^ 2 * a₀))) ∈ V.1 := by
    rw [key]
    refine sub_mem (add_mem (V.1.mul_mem _ _ ht h2) (hsm _ _ (V.1.mul_mem _ _ ht
      (V.1.mul_mem _ _ hu h1)))) (hsm _ _ (V.1.mul_mem _ _ hu (V.1.mul_mem _ _ hu h0)))
  have hs : ∀ (z : k) (x : F), φ (z • x) = z • φ x := fun z x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [expansion_coeff_eq_coeff_unif_sq_mul hE]
    exact hasNoNegativeCoeff_expansion_of_mem hE hm _ (by omega)
  · rw [expansion_coeff_eq_coeff_unif_sq_mul hE, show (-2 : ℤ) + 2 = 0 by norm_num, key, map_sub, map_add, hs,
      hs, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_smul,
      HahnSeries.coeff_smul, expansion_coeff_zero_unif_mul hE h2, expansion_coeff_zero_unif_mul hE (V.1.mul_mem _ _ hu h1), map_mul φ (t * u),
      coeff_zero_mul_of_hasNoNegativeCoeff (hasNoNegativeCoeff_expansion_of_mem hE hu) (hasNoNegativeCoeff_expansion_of_mem hE (V.1.mul_mem _ _ hu h0)), map_mul φ (t * u) a₀,
      coeff_zero_mul_of_hasNoNegativeCoeff (hasNoNegativeCoeff_expansion_of_mem hE hu) (hasNoNegativeCoeff_expansion_of_mem hE h0)]
    simp only [smul_eq_mul]
    ring

end
end G
end PadicSections
