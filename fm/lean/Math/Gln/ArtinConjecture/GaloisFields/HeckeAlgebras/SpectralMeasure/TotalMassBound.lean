import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.PairMoments
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal NNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

def complexPhase {k : Type} [Field k] [NumberField k] (g : Dat k → ℂ) (y : Dat k) : ℂ :=
  if g y = 0 then 0 else g y / (‖g y‖ : ℂ)

theorem norm_phs_le_one {k : Type} [Field k] [NumberField k] (g : Dat k → ℂ) (y : Dat k) : ‖complexPhase g y‖ ≤ 1 := by
  unfold complexPhase; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h)]

theorem measurable_phs {k : Type} [Field k] [NumberField k] {g : Dat k → ℂ} (hg : Measurable g) : Measurable (complexPhase g) :=
  Measurable.ite (measurableSet_eq_fun hg measurable_const) measurable_const
    (hg.div (Complex.measurable_ofReal.comp hg.norm))

theorem star_phs_mul_eq_norm {k : Type} [Field k] [NumberField k] (g : Dat k → ℂ) (y : Dat k) :
    star (complexPhase g y) * g y = (‖g y‖ : ℂ) := by
  unfold complexPhase; split_ifs with h
  · simp [h]
  · have hn : (‖g y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj',
      sq, mul_div_assoc, div_self hn, mul_one]

theorem phs_mul_norm {k : Type} [Field k] [NumberField k] (g : Dat k → ℂ) (y : Dat k) :
    complexPhase g y * (‖g y‖ : ℂ) = g y := by
  unfold complexPhase; split_ifs with h
  · simp [h]
  · have hn : (‖g y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [div_mul_cancel₀ _ hn]

section mass
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} [Z.μ.IsMulRightInvariant]
  [NeZero r] {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}
  (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) (a b : SphericalL2Submodule₂ Z Sg)
include hS

theorem Φ_le {m : (PlaceCartanIndex Sg r → ℂ) → ℂ} (hm : IsBoundedMeasurable₃ m) (hm1 : ∀ x, ‖m x‖ ≤ 1) (w : HS Z Sg) : ‖Φ m w‖ ≤ ‖w‖ := by
  have := (hS.2.1 w).1
  have e1 := Φ_norm hS hm w
  have e2 := Φ_norm hS boundedMeasurable_one₂ w
  rw [hS.1, ContinuousLinearMap.one_apply] at e2
  have : ‖Φ m w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [e1, e2]
    refine integral_mono (int_sq hS hm w) (int_sq hS boundedMeasurable_one₂ w) fun x => ?_
    simp only [Pi.one_apply, norm_one, one_pow]
    exact pow_le_one₀ (norm_nonneg _) (hm1 x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem int_mΦ {m : (PlaceCartanIndex Sg r → ℂ) → ℂ} (hm : IsBoundedMeasurable₃ m) (w : HS Z Sg) : ∫ x, m x ∂μ w = ⟪w, Φ m w⟫_ℂ := by
  have := inner_Phi hS boundedMeasurable_one₂ hm w
  rw [hS.1, ContinuousLinearMap.one_apply] at this
  rw [this]; simp

theorem mass_bd : ∫ y, ‖gP μ a b y‖ ∂ρP μ a b ≤ ‖toH Z Sg a‖ * ‖toH Z Sg b‖ := by
  have hρ := ρP_fin hS a b
  have hfin := fun j => νP_fin hS a b j
  set d := complexPhase (gP μ a b)
  have hdm : Measurable d := measurable_phs (measurable_gP hS a b)
  set m : (PlaceCartanIndex Sg r → ℂ) → ℂ := fun x => star (d (piD Sg x))
  have hm : IsBoundedMeasurable₃ m := ⟨continuous_star.measurable.comp (hdm.comp (measurable_coordinateMap Sg)), 1, fun x => by simpa [m] using norm_phs_le_one _ _⟩
  have hsd : ∀ j, Integrable (fun y => star (d y)) (νP μ a b j) := fun j =>
    Integrable.of_bound (continuous_star.measurable.comp hdm).aestronglyMeasurable 1
      (ae_of_all _ fun y => by simpa using norm_phs_le_one _ y)
  have e1 : ((∫ y, ‖gP μ a b y‖ ∂ρP μ a b : ℝ) : ℂ) = ∫ y, star (d y) * gP μ a b y ∂ρP μ a b := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun y => (star_phs_mul_eq_norm _ y).symm)
  have e2 : ∫ y, star (d y) * gP μ a b y ∂ρP μ a b = ⟪toH Z Sg b, Φ m (toH Z Sg a)⟫_ℂ := by
    rw [integral_mul_polarizedDensity hS a b hsd, ← pol_inner (Φ m) (toH Z Sg b) (toH Z Sg a)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [show νP μ a b j = Measure.map (piD Sg) (μ (toH Z Sg (uP a b j))) from rfl,
      integral_map (measurable_coordinateMap Sg).aemeasurable
        (show AEStronglyMeasurable (fun y => star (d y)) _ from (continuous_star.measurable.comp hdm).aestronglyMeasurable),
      int_mΦ hS hm]
    rw [show toH Z Sg (uP a b j) = toH Z Sg a + Complex.I ^ (j : ℕ) • toH Z Sg b by
      rw [uP, map_add, map_smul]]
  have hnn : 0 ≤ ∫ y, ‖gP μ a b y‖ ∂ρP μ a b := integral_nonneg fun y => norm_nonneg _
  calc ∫ y, ‖gP μ a b y‖ ∂ρP μ a b = ‖((∫ y, ‖gP μ a b y‖ ∂ρP μ a b : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = ‖⟪toH Z Sg b, Φ m (toH Z Sg a)⟫_ℂ‖ := by rw [e1, e2]
    _ ≤ ‖toH Z Sg b‖ * ‖Φ m (toH Z Sg a)‖ := by
        have := norm_inner_le_norm (𝕜 := ℂ) (toH Z Sg b) (Φ m (toH Z Sg a)); exact this
    _ ≤ ‖toH Z Sg b‖ * ‖toH Z Sg a‖ := mul_le_mul_of_nonneg_left (Φ_le hS hm (fun x => by simpa [m] using norm_phs_le_one _ _) _)
        (norm_nonneg _)
    _ = ‖toH Z Sg a‖ * ‖toH Z Sg b‖ := mul_comm _ _

end mass
end ArtinGaloisProofs.HeckeSpectralMeasurePair
