import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Residues.LaurentSeries

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
  {φ : F →ₐ[k] LaurentSeries k}

theorem hasNoNegativeCoeff_expansion_of_mem (hE : IsLaurentExpansionAt V t φ) {f : F} (hf : f ∈ V.1) : HasNoNegativeCoeff (φ f) :=
  (hE.2.2 f).1 ((V.1.valuation_le_one_iff f).2 hf)

theorem expansion_coeff_unif_mul_succ (hE : IsLaurentExpansionAt V t φ) (f : F) (n : ℤ) :
    (φ (t * f)).coeff (n + 1) = (φ f).coeff n := by
  rw [map_mul, hE.2.1, laurent_coeff_X_mul_succ]

theorem expansion_coeff_zero_unif_mul (hE : IsLaurentExpansionAt V t φ) {g : F} (hg : g ∈ V.1) : (φ (t * g)).coeff 0 = 0 := by
  have := expansion_coeff_unif_mul_succ hE g (-1)
  simp only [show (-1 : ℤ) + 1 = 0 by norm_num] at this
  rw [this]
  exact hasNoNegativeCoeff_expansion_of_mem hE hg (-1) (by norm_num)

theorem residue_smul_D_unif_eq_coeff (hE : IsLaurentExpansionAt V t φ) {r : KaehlerDifferential k F →ₗ[k] k}
    (hres : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h)) (a : F) :
    r (a • KaehlerDifferential.D k F t) = (φ a).coeff (-1) := by
  rw [hres, hE.2.1, laurentResidueMulDeriv_X]

theorem mul_expansion_coeff_eq_coeff_deriv (hE : IsLaurentExpansionAt V t φ) {r : KaehlerDifferential k F →ₗ[k] k}
    (hres : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h)) {g a : F}
    (hg : KaehlerDifferential.D k F g = a • KaehlerDifferential.D k F t) (n : ℤ) :
    (n : k) * (φ g).coeff n = (φ a).coeff (n - 1) := by
  have h1 : φ (t ^ (-n)) = HahnSeries.single (-n) (1 : k) := by
    rw [map_zpow₀, hE.2.1, laurent_X_zpow_eq_single]
  have h2 := hres (t ^ (-n)) g
  rw [h1, laurentResidueMulDeriv_single, hg, smul_smul, residue_smul_D_unif_eq_coeff hE hres, map_mul, h1,
    HahnSeries.coeff_single_mul, one_mul] at h2
  rw [← h2]
  congr 1
  ring

end
end G
end PadicSections
