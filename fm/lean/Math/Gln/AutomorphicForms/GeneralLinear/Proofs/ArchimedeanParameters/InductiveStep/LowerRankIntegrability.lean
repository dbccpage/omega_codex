import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.KernelBound

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {m n r : ℕ}

theorem modulus_zero₃ : md (0 : 𝕜) = 0 := by
  unfold md
  rw [norm_zero, zero_pow (by have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.one_le_realDegree₂ (𝕜 := 𝕜); omega)]

theorem mp_sub_one {t : 𝕜} (ht : t ≠ 0) (e : ℂ) : mp t (e - 1) = mp t e / md t := by
  rw [sub_eq_add_neg, mp_add, div_eq_mul_inv]
  congr 1
  unfold mp
  rw [neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (md_pos ht)]

theorem iwasawaIntegrand_zero (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) : inI (fun _ => (0 : ℂ)) o t = 0 := by
  unfold inI; split_ifs <;> simp

theorem lower_rank_integrand_eq_zero (h : m + 1 ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W'' : GL (Fin (m + 1)) 𝕜 → ℂ) (Φ : (Fin (m + 1) → 𝕜) → ℂ) (s : ℂ)
    (y : Fin (m + 1) → 𝕜) (hy : y ∉ tsupport Φ) (h0 : y (Fin.last m) ≠ 0) :
    (fun a : GL (Fin m) 𝕜 => SuccRankIntegrand h W W'' Φ s (up m.le_succ a * eta y) * mp a.val.det (-1)) = fun _ => 0 := by
  funext a
  unfold SuccRankIntegrand
  rw [lrow_up_mul_eta a h0, image_eq_zero_of_notMem_tsupport hy]; simp

theorem J0_int [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) [IsProbabilityMeasure ν]
    (Φ₀ : (GL (Fin n) 𝕜 × GL (Fin m) 𝕜) × GL (Fin r) 𝕜 → ℂ) (hΦ₀ : Continuous Φ₀) (q : GL (Fin n) 𝕜 × GL (Fin m) 𝕜) (Bc : ℝ) (G : Og 𝕜 r → ℝ)
    (hG : Integrable G (ν.prod (Measure.pi fun _ => μ))) (hae : ∀ᵐ o ∂ν, IsUnitaryGL o) (hb : ∀ p : Og 𝕜 r, IsUnitaryGL p.1 → ‖J0 Φ₀ q p‖ ≤ Bc * G p) :
    Integrable (J0 Φ₀ q) (ν.prod (Measure.pi fun _ => μ)) := by
  refine (hG.const_mul Bc).mono' ?_ ((Measure.quasiMeasurePreserving_fst.ae hae).mono fun p hp => hb p hp)
  have := (J0_meas (fun z : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 => Φ₀ ((z.1, q.2), z.2)) (hΦ₀.comp (by fun_prop))).comp
    (f := fun p : Og 𝕜 r => (q.1, p)) (measurable_const.prodMk measurable_id)
  exact this.aestronglyMeasurable

end GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
