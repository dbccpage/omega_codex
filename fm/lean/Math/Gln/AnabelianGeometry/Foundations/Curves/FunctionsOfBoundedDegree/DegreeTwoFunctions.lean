import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.TwoValuations
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.BoundedExpansion
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.SeparatingFunctions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.ValuationsAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace DegreeTwoDivisor

open B Polynomial Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_two (hF : IsFunField k F) [IsAlgClosed k] (A B : HPlace k F) :
    HDiv.deg (Finsupp.single A (1:ℤ) + Finsupp.single B 1 : HDiv k F) = 2 := by
  obtain ⟨-, -, -, -, -, hd, -⟩ := V.CBaseT_base k F hF
  rw [RiemannRochSpaceMul.deg_add, RiemannRochSpaceMul.deg_single, RiemannRochSpaceMul.deg_single, hd, hd]
  norm_num

theorem eff_two (A B : HPlace k F) : (0 : HDiv k F) ≤ Finsupp.single A (1:ℤ) + Finsupp.single B 1 :=
  add_nonneg (Finsupp.single_nonneg.2 zero_le_one) (Finsupp.single_nonneg.2 zero_le_one)

theorem le_aux (E₁ E₂ : HDiv k F) (h1 : 0 ≤ E₁) {a n : ℕ} (han : a ≤ n) :
    a • E₁ + E₂ ≤ n • E₁ + E₂ := by
  intro V
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have := h1 V
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  have : (a : ℤ) * E₁ V ≤ n * E₁ V := mul_le_mul_of_nonneg_right (by exact_mod_cast han) this
  simpa [nsmul_eq_mul] using this

theorem le_aux2 (E₁ E₂ : HDiv k F) (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) {a n : ℕ} (han : a ≤ n) :
    a • E₁ ≤ n • E₁ + E₂ := by
  intro V
  have e1 := le_aux E₁ E₂ h1 han V
  have e2 := h2 V
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at e1 e2 ⊢
  omega

theorem one_mem [IsAlgClosed k] {E : HDiv k F} (hE : 0 ≤ E) : (1 : F) ∈ LSp E :=
  riemannRochSpace_mono₇ hE (mem_riemannRochSpace_iff_inL₃.2 fun V t _ => by simp)


theorem no_two (hk : IsAlgClosed k) (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (hg2 : 2 ≤ g)
    {A B B' : HPlace k F} (hAB : A ≠ B) (hBB : B ≠ B') {h h' : F}
    (hh : h ∈ LSp (Finsupp.single A (1:ℤ) + Finsupp.single B 1))
    (hh' : h' ∈ LSp (Finsupp.single A (1:ℤ) + Finsupp.single B' 1))
    (hA : 1 < A.1.valuation h) (hB : 1 < B.1.valuation h) (hA' : 1 < A.1.valuation h') : False := by
  have := hk
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k F hF
  set E₁ : HDiv k F := Finsupp.single A (1:ℤ) + Finsupp.single B 1 with hE₁
  set E₂ : HDiv k F := Finsupp.single A (1:ℤ) + Finsupp.single B' 1 with hE₂
  have hle : B.1.valuation h' ≤ 1 := by
    obtain ⟨t, ht⟩ := hu B
    have := mem_riemannRochSpace_iff_inL₃.1 hh' B t ht
    have e : E₂ B = 0 := by simp [hE₂, Finsupp.single_apply, hAB, hBB]
    rwa [e, neg_zero, zpow_zero] at this
  obtain ⟨w, hw, hwB, hwA⟩ : ∃ w, w ∈ LSp E₂ ∧ B.1.valuation w = 1 ∧ 1 < A.1.valuation w := by
    rcases eq_or_lt_of_le hle with h1 | h1
    · exact ⟨h', hh', h1, hA'⟩
    · refine ⟨h' + 1, add_mem hh' (one_mem (eff_two A B')), ?_, ?_⟩
      · rw [Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
      · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one])]
        exact hA'
  set D : HDiv k F := g • E₁ + E₂ with hD
  have hmem1 : ∀ a < g + 1, h ^ a * 1 ∈ LSp D := fun a ha => by
    rw [mul_one]
    refine riemannRochSpace_mono₇ ?_ (FunctionFieldLFunctionRoots.pow_mem_LSp_smul hh a)
    exact le_aux2 E₁ E₂ (eff_two A B) (eff_two A B') (by omega)
  have hmem2 : ∀ a < g + 1, h ^ a * w ∈ LSp D := fun a ha => by
    refine riemannRochSpace_mono₇ ?_ (RiemannRochSpaceMul.riemannRochSpace_mul_mem (FunctionFieldLFunctionRoots.pow_mem_LSp_smul hh a) hw)
    exact le_aux E₁ E₂ (eff_two A B) (by omega)
  let ev : degreeLT k (g + 1) →ₗ[k] F := (aeval h).toLinearMap ∘ₗ (degreeLT k (g + 1)).subtype
  let Φ : (degreeLT k (g + 1) × degreeLT k (g + 1)) →ₗ[k] F :=
    ev.coprod (LinearMap.mulRight k w ∘ₗ ev)
  have hΦ : ∀ x, Φ x = aeval h (x.1 : k[X]) + aeval h (x.2 : k[X]) * w := fun x => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hΦ] at hx
    have hcA : ∀ c : k, c ≠ 0 → A.1.valuation (algebraMap k F c) = 1 := fun c hc => K.HyperellipticPrincipalDivisors.const_val A hc
    have hcB : ∀ c : k, c ≠ 0 → B.1.valuation (algebraMap k F c) = 1 := fun c hc => K.HyperellipticPrincipalDivisors.const_val B hc
    obtain ⟨h1, h2⟩ := PolynomialValuationBound.inj_core A.1.valuation B.1.valuation hcA hcB hA hB hwB hwA _ _ hx
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hrange : LinearMap.range Φ ≤ LSp D := by
    rintro _ ⟨x, rfl⟩
    rw [hΦ]
    refine add_mem ?_ (PolynomialDegreeDimensionCount.aeval_mul_mem hmem2 x.2.2)
    have := PolynomialDegreeDimensionCount.aeval_mul_mem hmem1 x.1.2
    rwa [mul_one] at this
  have hfd := (hg.1 D).1
  have h1 := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
    (degreeLTEquiv k (g + 1)).finrank_eq, Module.finrank_fin_fun] at h1
  have hdeg : HDiv.deg D = 2 * (g : ℤ) + 2 := by
    rw [hD, RiemannRochSpaceMul.deg_add, PolynomialDegreeDimensionCount.deg_nsmul, deg_two hF, deg_two hF]
    ring
  have hrr := K.finrank_LSp_of_large_degree V.CBaseT_base riemannRoch_all_function_fields hF hg D (by rw [hdeg]; omega)
  rw [hdeg] at hrr
  omega

end DegreeTwoDivisor
end G
end PadicSections
