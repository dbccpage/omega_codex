import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightMeasurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem modulus_nonneg_rclike (x : 𝕜) : 0 ≤ md x := pow_nonneg (norm_nonneg _) _

theorem diagUnit_val_of_ne_zero (b : Tri r → 𝕜) (a : Fin r) (h : b (dgT a) ≠ 0) : (ArchimedeanRankinSelberg.du b a).val = b (dgT a) := by simp [ArchimedeanRankinSelberg.du, h]

theorem right_shifted_section_pointwise (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hflw : PrincipalSeriesLowerTriangularValues) (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X X' : List CharacterEntry) (f F : GL (Fin r) 𝕜 → ℂ) (σ : Fin r → ℝ)
    (hF : F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X') (hx : ∀ a, xr r X' a = ((xr r X a).1, (xr r X a).2 + σ a))
    (he : ∀ (h o : GL (Fin r) 𝕜) Y, hY (n := n) (h * o) Y = hY h Y * up hr o)
    (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) (hFo : F (wl r * o) = f (wl r * o)) (b : Tri r → 𝕜) (hb : ∀ a, b (dgT a) ≠ 0) (Y : Fin r → Fin (n - r - 1) → 𝕜) :
    ‖UnfoldedIntegrandRight hr W X f ((o, b), Y) * ((∏ a, md (b (dgT a)) ^ σ a : ℝ) : ℂ)‖ =
      ‖F (wl r * (ArchimedeanWhittakerIntegrals.lw b * o))‖ * (‖W (sg n ^ r * hY (ArchimedeanWhittakerIntegrals.lw b * o) Y)‖ * md (ArchimedeanWhittakerIntegrals.lw b * o).val.det ^ (-((n : ℝ) - r) / 2)) * ∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1) := by
  obtain ⟨h1, h2⟩ := hflw 𝕜 r X' F hF b o hb
  have hu : ∀ a, 0 < md (b (dgT a)) := fun a => md_pos (hb a)
  have hdet : md (ArchimedeanWhittakerIntegrals.lw b * o).val.det = ∏ a, md (b (dgT a)) := by
    rw [Units.val_mul, det_mul, (hch 𝕜).1, modulus_det_eq_one_of_unitary o ho, mul_one]
    have e : (ArchimedeanWhittakerIntegrals.lw b).val.det = ∏ a, b (dgT a) := by
      have e0 : (dt (ArchimedeanWhittakerIntegrals.lw b)).val = (ArchimedeanWhittakerIntegrals.lw b).val.det := rfl
      rw [← e0, h2, Units.coe_prod]; exact prod_congr rfl fun a _ => diagUnit_val_of_ne_zero b a (hb a)
    rw [e, modulus_finset_prod]
  have hn : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ‖ch x t‖ = md t.val ^ x.2.re := fun x t => (((hch 𝕜).2.2.2.1 x).2.2 t 1).2.2.2.2.1
  have hL : ‖∏ a, ch (xr r X a) (ArchimedeanRankinSelberg.du b a) * ((md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)‖ =
      ∏ a, (md (b (dgT a)) ^ (xr r X a).2.re * md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1)) := by
    rw [norm_prod]
    refine prod_congr rfl fun a _ => ?_
    rw [norm_mul, hn, diagUnit_val_of_ne_zero b a (hb a), Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hu a).le _)]
  have hS : ‖((∏ a, md (b (dgT a)) ^ σ a : ℝ) : ℂ)‖ = ∏ a, md (b (dgT a)) ^ σ a := by
    rw [Complex.norm_real, Real.norm_of_nonneg (prod_nonneg fun a _ => Real.rpow_nonneg (hu a).le _)]
  have hR : ‖∏ a : Fin r, ch (xr r X' a) (ArchimedeanRankinSelberg.du b a) * mp (b (dgT a)) ((a.val : ℂ) - ((r : ℂ) - 1) / 2)‖ =
      ∏ a : Fin r, (md (b (dgT a)) ^ ((xr r X a).2.re + σ a) * md (b (dgT a)) ^ ((a.val : ℝ) - ((r : ℝ) - 1) / 2)) := by
    rw [norm_prod]
    refine prod_congr rfl fun a _ => ?_
    rw [norm_mul, hn, diagUnit_val_of_ne_zero b a (hb a), LeftMajorant.mp_nrm (hb a), hx a]
    have e1 : ((a.val : ℂ) - ((r : ℂ) - 1) / 2).re = (a.val : ℝ) - ((r : ℝ) - 1) / 2 := by simp
    rw [e1]
    simp [md]
  rw [h1, hFo, hdet, norm_mul, hS, norm_mul _ (f _), hR]
  unfold UnfoldedIntegrandRight
  simp only
  rw [norm_mul, norm_mul, hL, mul_assoc (sg n ^ r), ← he, mul_assoc (‖f (wl r * o)‖ * _), expo r n _ _ σ hu]
  ring

theorem zer (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (b : Tri r → 𝕜) (a₀ : Fin r) (h0 : b (dgT a₀) = 0)
    (Y : Fin r → Fin (n - r - 1) → 𝕜) : UnfoldedIntegrandRight hr W X f ((o, b), Y) = 0 := by
  unfold UnfoldedIntegrandRight
  have hne : -((n : ℝ) - 1) / 2 - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    intro h; linarith
  rw [prod_eq_zero (mem_univ a₀), mul_zero]
  simp only [h0, modulus_zero_eq, Real.zero_rpow hne]
  simp

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem step1 (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hflw : PrincipalSeriesLowerTriangularValues) (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W)
    (X X' : List CharacterEntry) (f F : GL (Fin r) 𝕜 → ℂ) (hf : Continuous f) (σ : Fin r → ℝ)
    (hF : F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X') (hx : ∀ a, xr r X' a = ((xr r X a).1, (xr r X a).2 + σ a))
    (he : ∀ (h o : GL (Fin r) 𝕜) Y, hY (n := n) (h * o) Y = hY h Y * up hr o)
    (hFo : ∀ o, IsUnitaryGL o → F (wl r * o) = f (wl r * o)) :
    ∫⁻ p, ‖UnfoldedIntegrandRight hr W X f p * ∏ a, (md (p.1.2 (dgT a)) ^ σ a : ℝ)‖ₑ ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) ≤
      ∫⁻ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), ‖F (wl r * (ArchimedeanWhittakerIntegrals.lw p.2 * p.1))‖ₑ * DualIntegrandWeight μ n W (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * ENNReal.ofReal (∏ a : Fin r, md (p.2 (dgT a)) ^ (-(a.val : ℝ) - 1)) ∂ν.prod (Measure.pi fun _ => μ) := by
  have := sfM μ r (n - r - 1)
  have := hν.1
  rw [lintegral_prod _ (G_meas hr W hW X f hf σ he).enorm.aemeasurable]
  refine lintegral_mono_ae ?_
  have hk : ∀ᵐ p ∂ν.prod (Measure.pi fun _ : Tri r => μ), IsUnitaryGL p.1 := Measure.quasiMeasurePreserving_fst.ae hν.2.1
  filter_upwards [hk] with ⟨o, b⟩ ho
  by_cases hb : ∀ a, b (dgT a) ≠ 0
  · have hu : ∀ a, 0 < md (b (dgT a)) := fun a => md_pos (hb a)
    have e : ∀ Y, ‖UnfoldedIntegrandRight hr W X f ((o, b), Y) * ((∏ a, md (b (dgT a)) ^ σ a : ℝ) : ℂ)‖ₑ =
        ‖F (wl r * (ArchimedeanWhittakerIntegrals.lw b * o))‖ₑ * (‖W (sg n ^ r * hY (ArchimedeanWhittakerIntegrals.lw b * o) Y)‖ₑ * ENNReal.ofReal (md (ArchimedeanWhittakerIntegrals.lw b * o).val.det ^ (-((n : ℝ) - r) / 2))) *
          ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1)) := fun Y => by
      rw [← ofReal_norm, right_shifted_section_pointwise hch hflw hr W X X' f F σ hF hx he o ho (hFo o ho) b hb Y,
        ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (modulus_nonneg_rclike _) _))), ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    simp only [e]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ enorm_ne_top, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact le_rfl
  · push Not at hb
    obtain ⟨a₀, h0⟩ := hb
    simp [zer hr W X f o b a₀ h0]

end GeneralLinearForms.Proofs₂.RightTriangularIntegral
