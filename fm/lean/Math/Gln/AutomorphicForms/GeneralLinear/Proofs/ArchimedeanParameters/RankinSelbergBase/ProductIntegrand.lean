import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Entire
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.PlaceByPlace

open Matrix MeasureTheory Filter
open scoped Topology ENNReal Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.ParameterTestIntegral GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
variable {𝕜 : Type} [RCLike 𝕜] {n r m : ℕ}

theorem measurable_uu [MeasurableSpace 𝕜] [BorelSpace 𝕜] : Measurable (uu : Mx n 𝕜 → GL (Fin n) 𝕜) := by
  have := (continuousOn_uu (𝕜 := 𝕜) (n := n)).measurable_piecewise (g := fun _ => (1 : GL (Fin n) 𝕜)) continuousOn_const open_u.measurableSet
  convert this using 1
  funext x
  by_cases hx : x ∈ {x : Mx n 𝕜 | IsUnit (of x)}
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]; exact dif_neg hx

theorem measurable_JJ [MeasurableSpace 𝕜] [BorelSpace 𝕜] (Φ : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) :
    Measurable (fun q : GL (Fin n) 𝕜 × IntegrationDomain 𝕜 r m => ParametrisedIntegrand Φ q.1 q.2) := by
  have ho : IsOpen {q : GL (Fin n) 𝕜 × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0} := openU.preimage continuous_snd
  have := (continuousOn_parametrisedIntegrand Φ hΦ).measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const ho.measurableSet
  convert this using 1
  funext q
  by_cases hq : q ∈ {q : GL (Fin n) 𝕜 × IntegrationDomain 𝕜 r m | ∀ i, q.2.1.2 i ≠ 0}
  · rw [Set.piecewise_eq_of_mem _ _ _ hq]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hq]; unfold ParametrisedIntegrand inI; exact dif_neg hq

theorem size_pos₂ (x : GL (Fin n) 𝕜) : 0 < bn x := by
  unfold bn
  have : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  linarith

section
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]
  (ρ : Measure (IntegrationDomain 𝕜 r m)) [SFinite ρ]
  (Φ : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) (κ : GL (Fin n) 𝕜 → ℂ) (hκ : Measurable κ)
  (q : ℕ) (C₀ : ℝ) (hC : 0 ≤ C₀) (G : IntegrationDomain 𝕜 r m → ℝ) (hG : Integrable G ρ) (hI : IGc μ (fun x => κ x * (bn x ^ q : ℝ)))
  (hae : ∀ᵐ p ∂ρ, IsUnitaryGL p.1.1) (hb : ∀ g p, IsUnitaryGL p.1.1 → ‖ParametrisedIntegrand Φ g p‖ ≤ (C₀ * bn g) ^ q * G p)

def ProductIntegrand (Φ : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (κ : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) (p : IntegrationDomain 𝕜 r m) : ℂ :=
  if IsUnit (of x) then κ (uu x) * ParametrisedIntegrand Φ (uu x) p / md (of x).det ^ n else 0

include hΦ hκ in
theorem measurable_uncurry_product_integrand : Measurable (Function.uncurry (ProductIntegrand Φ κ)) := by
  unfold Function.uncurry ProductIntegrand
  refine Measurable.ite (open_u.measurableSet.preimage measurable_fst) ?_ measurable_const
  refine Measurable.div (Measurable.mul (hκ.comp (measurable_uu.comp measurable_fst))
    ((measurable_JJ Φ hΦ).comp ((measurable_uu.comp measurable_fst).prodMk measurable_snd))) ?_
  have : Continuous fun x : Mx n 𝕜 => ((md (of x).det : ℝ) : ℂ) ^ n :=
    (Complex.continuous_ofReal.comp (modulus_continuous₂.comp GeneralLinearForms.GodementJacquet.ZetaIntegrability.cont_det)).pow n
  exact this.measurable.comp measurable_fst

include hΦ hκ hC hG hI hae hb in
theorem integrable_uncurry_product_integrand : Integrable (Function.uncurry (ProductIntegrand Φ κ)) ((muM μ n n).prod ρ) := by
  have hH : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  unfold IGc at hI
  have h1 := (hI.norm.const_mul (C₀ ^ q)).mul_prod hG.abs
  refine h1.mono' (measurable_uncurry_product_integrand Φ hΦ κ hκ).aestronglyMeasurable ?_
  have hae' : ∀ᵐ z ∂((muM μ n n).prod ρ), IsUnitaryGL z.2.1.1 := (Measure.quasiMeasurePreserving_snd (μ := muM μ n n) (ν := ρ)).ae hae
  filter_upwards [hae'] with z hz
  unfold Function.uncurry ProductIntegrand
  by_cases hx : IsUnit (of z.1)
  · rw [if_pos hx, extend_zero_eq_ite_isUnit, if_pos hx]
    have hb' := hb (uu z.1) z.2 hz
    have hbn := size_pos₂ (uu z.1)
    rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hbn q).le]
    have h2 : ‖ParametrisedIntegrand Φ (uu z.1) z.2‖ ≤ (C₀ * bn (uu z.1)) ^ q * |G z.2| :=
      hb'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    rw [mul_pow] at h2
    calc ‖κ (uu z.1)‖ * ‖ParametrisedIntegrand Φ (uu z.1) z.2‖ / ‖((md (of z.1).det : ℝ) : ℂ) ^ n‖
        ≤ ‖κ (uu z.1)‖ * (C₀ ^ q * bn (uu z.1) ^ q * |G z.2|) / ‖((md (of z.1).det : ℝ) : ℂ) ^ n‖ := by gcongr
      _ = _ := by ring
  · rw [if_neg hx, norm_zero]; positivity

include hΦ hC hG hae hb in
theorem integrable_JJ (g : GL (Fin n) 𝕜) : Integrable (ParametrisedIntegrand Φ g) ρ := by
  refine (hG.const_mul ((C₀ * bn g) ^ q)).mono' ?_ (hae.mono fun p hp => hb g p hp)
  exact ((measurable_JJ Φ hΦ).comp (measurable_const.prodMk measurable_id) : Measurable fun p => ParametrisedIntegrand Φ g p).aestronglyMeasurable

include hΦ hκ hC hG hI hae hb in
theorem fubini_product_integrand : GeneralLinearIntegral μ (fun g => κ g * ∫ p, ParametrisedIntegrand Φ g p ∂ρ) = ∫ p, GeneralLinearIntegral μ (fun g => κ g * ParametrisedIntegrand Φ g p) ∂ρ := by
  have hH : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  unfold GeneralLinearIntegral
  have e1 : ∀ x, ex0 (fun g => κ g * ∫ p, ParametrisedIntegrand Φ g p ∂ρ) x / md (of x).det ^ n = ∫ p, ProductIntegrand Φ κ x p ∂ρ := by
    intro x
    unfold ProductIntegrand
    rw [extend_zero_eq_ite_isUnit]
    by_cases hx : IsUnit (of x)
    · simp only [if_pos hx]
      rw [integral_div, integral_const_mul]
    · simp only [if_neg hx]; simp
  have e2 : ∀ p x, ex0 (fun g => κ g * ParametrisedIntegrand Φ g p) x / md (of x).det ^ n = ProductIntegrand Φ κ x p := by
    intro p x
    unfold ProductIntegrand
    rw [extend_zero_eq_ite_isUnit]
    by_cases hx : IsUnit (of x)
    · simp only [if_pos hx]
    · simp only [if_neg hx]; simp
  simp_rw [e1, e2]
  exact integral_integral_swap (integrable_uncurry_product_integrand μ ρ Φ hΦ κ hκ q C₀ hC G hG hI hae hb)
end

end GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini
