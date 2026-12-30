import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Unfolding.AlmostEverywhereInvertible

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.LeftTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma sum_eq_sum_castLE_of_eq_zero (hr : r ≤ n) (F : Fin n → 𝕜) (hF : ∀ c : Fin n, ¬ c.val < r → F c = 0) : ∑ c, F c = ∑ k : Fin r, F (Fin.castLE hr k) := by
  refine (Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ (fun i hi => hF i fun h => hi ⟨⟨i.val, h⟩, rfl⟩) fun _ => rfl).symm

lemma sup_up (hr : r ≤ n) (y : GL (Fin r) 𝕜) : sup 0 (up hr y) = sup 0 y := by
  unfold sup
  rw [sum_eq_sum_castLE_of_eq_zero hr _ fun a ha => Finset.sum_eq_zero fun b _ => by
    split_ifs with h
    · rw [up_ent, dif_neg (fun e => ha e.1), if_neg (fun e => by rw [e] at h; omega)]
    · rfl]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_eq_sum_castLE_of_eq_zero hr _ fun b hb => by
    split_ifs with h
    · rw [up_ent, dif_neg (fun e => hb e.2), if_neg (fun e => by rw [← e] at h; simp at h)]
    · rfl]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.val_castLE]
  split_ifs with h
  · rw [up_ent, dif_pos ⟨a.2, b.2⟩]; rfl
  · rfl

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma measurable_mp_det_mul_comp_dt (κ : 𝕜ˣ → ℂ) (hκ : Continuous κ) (z : ℂ) : Measurable fun h : GL (Fin r) 𝕜 => mp h.val.det z * κ (dt h) := by
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  have hd : Measurable fun h : GL (Fin r) 𝕜 => h.val.det := (Continuous.matrix_det Units.continuous_val).measurable
  have hdt : Continuous (dt : GL (Fin r) 𝕜 → 𝕜ˣ) :=
    Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩
  refine Measurable.mul ?_ (hκ.comp hdt).measurable
  unfold mp
  exact (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_log.comp (h2.comp hd)))).cexp

lemma core (hflw : PrincipalSeriesLowerTriangularValues) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (n : ℕ) (cl cu : ℝ) (hcl : 0 < cl)
    (hmap : (ν.prod ((Measure.pi fun _ : Tri r => μ).withDensity fun b => ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1)))).map (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1) = ENNReal.ofReal cl • mG μ r)
    (hhg : ∀ F : GL (Fin r) 𝕜 → ℂ, (IGc μ F ↔ Integrable F (mG μ r)) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂mG μ r)
    (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X)
    (hunf : ∀ A κ : GL (Fin r) 𝕜 → ℂ, (∀ y h : GL (Fin r) 𝕜, Uni y → A (y * h) = ek (1 * sup 0 y) * A h ∧ κ (y * h) = κ h) → IGc μ (fun h => A h * f (wl r * h) * κ h) →
      INi μ ν (fun h => A h * Wf μ (-1) X f h * κ h) ∧ UnipotentQuotientIntegral₄ μ ν (fun h => A h * Wf μ (-1) X f h * κ h) = cu * GeneralLinearIntegral μ fun h => A h * f (wl r * h) * κ h)
    (κ : 𝕜ˣ → ℂ) (hκc : Continuous κ) (hκ : ∀ w t : 𝕜ˣ, ‖w.val‖ = 1 → κ (w * t) = κ t)
    (A : GL (Fin r) 𝕜 → ℂ) (hAm : Measurable A) (hA : ∀ y h : GL (Fin r) 𝕜, Uni y → A (y * h) = ek (1 * sup 0 y) * A h)
    (hI : Integrable (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => f (wl r * p.1) * A (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * (∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du p.2 a) * ((md (p.2 (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)) * κ (∏ a, ArchimedeanRankinSelberg.du p.2 a)) (ν.prod (Measure.pi fun _ => μ))) :
    UnipotentQuotientIntegral₄ μ ν (fun h => A h * Wf μ (-1) X f h * mp h.val.det (0 - ((n : ℂ) - r) / 2) * κ (dt h)) = ((cu / cl : ℝ) : ℂ) *
      ∫ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), f (wl r * p.1) * A (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * (∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du p.2 a) * ((md (p.2 (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)) * κ (∏ a, ArchimedeanRankinSelberg.du p.2 a) ∂(ν.prod (Measure.pi fun _ => μ)) := by
  have := hν.1
  have hfc : Continuous f := GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.continuous_of_smoothAt_id hf.1
  have hFm : Measurable fun h : GL (Fin r) 𝕜 => A h * f (wl r * h) * (mp h.val.det (0 - ((n : ℂ) - r) / 2) * κ (dt h)) :=
    (hAm.mul (hfc.comp (continuous_const_mul _)).measurable).mul (measurable_mp_det_mul_comp_dt κ hκc _)
  have hae : ∀ᵐ p : GL (Fin r) 𝕜 × (Tri r → 𝕜) ∂(ν.prod (Measure.pi fun _ => μ)),
      A (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * f (wl r * (ArchimedeanWhittakerIntegrals.lw p.2 * p.1)) * (mp (ArchimedeanWhittakerIntegrals.lw p.2 * p.1).val.det (0 - ((n : ℂ) - r) / 2) * κ (dt (ArchimedeanWhittakerIntegrals.lw p.2 * p.1))) * ((rr p.2 : ℝ) : ℂ) =
      f (wl r * p.1) * A (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * (∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du p.2 a) * ((md (p.2 (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)) * κ (∏ a, ArchimedeanRankinSelberg.du p.2 a) :=
    (ae_good μ ν hν).mono fun p hp => section_unfolding_pointwise hflw n X f hf κ hκ _ p.1 p.2 hp.1 hp.2
  obtain ⟨g1, g2⟩ := keyK μ ν cl hcl hmap hhg _ hFm (hI.congr (hae.mono fun p hp => hp.symm))
  have g3 := (hunf A (fun h => mp h.val.det (0 - ((n : ℂ) - r) / 2) * κ (dt h)) (fun y h hy => ⟨hA y h hy, by
    simp only [detUnit_map_mul, detUnit_of_unipotent y hy, one_mul, Units.val_mul, det_mul, GeneralLinearForms.Proofs₂.CellParametrisation.det_uni y hy]⟩) g1).2
  rw [integral_congr_ae hae] at g2
  have e : (fun h => A h * Wf μ (-1) X f h * mp h.val.det (0 - ((n : ℂ) - r) / 2) * κ (dt h)) = fun h => A h * Wf μ (-1) X f h * (mp h.val.det (0 - ((n : ℂ) - r) / 2) * κ (dt h)) := by
    funext h; ring
  rw [e, g3, ← g2]
  have : (cl : ℂ) ≠ 0 := by exact_mod_cast hcl.ne'
  push_cast; field_simp

end GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
