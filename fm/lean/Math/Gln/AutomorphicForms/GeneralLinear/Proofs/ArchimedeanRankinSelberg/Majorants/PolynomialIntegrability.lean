import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.LeftProductBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem one_le_prod_one_add_ite (r : ℕ) (u ρ : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) (hρ : ∀ i, 0 ≤ ρ i) :
    1 ≤ ∏ i : Fin r, (1 + if i.val = 0 then (u i)⁻¹ else 0) * (1 + if i.val + 1 < r then ρ i else 0) := by
  have a1 : ∀ i : Fin r, 1 ≤ (1 + if i.val = 0 then (u i)⁻¹ else 0) * (1 + if i.val + 1 < r then ρ i else 0) := fun i => by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · split_ifs
      · have := inv_nonneg.2 (hu i); linarith
      · simp
    · split_ifs
      · linarith [hρ i]
      · simp
  simpa using prod_le_prod_of_subset_of_one_le₀ (empty_subset (univ : Finset (Fin r))) (fun i _ => zero_le_one.trans (a1 i)) (fun i _ _ => a1 i)

variable {𝕜 : Type} [RCLike 𝕜]

theorem one_add_norm_le_rescaled_mul_prod (r l : ℕ) (T : Fin r → 𝕜ˣ) (Y : Fin r → Fin l → 𝕜) :
    1 + ‖Y‖ ≤ (1 + ‖fun a k => (T a).val⁻¹ * Y a k‖) * ∏ i, (1 + ‖(T i).val‖) := by
  set Z : Fin r → Fin l → 𝕜 := fun a k => (T a).val⁻¹ * Y a k with hZ
  set P := ∏ i, (1 + ‖(T i).val‖) with hP
  have o1 : ∀ i : Fin r, 1 ≤ 1 + ‖(T i).val‖ := fun i => by linarith [norm_nonneg (T i).val]
  have hs : ∀ a : Fin r, 1 + ‖(T a).val‖ ≤ P := fun a => by
    simpa using prod_le_prod_of_subset_of_one_le₀ (subset_univ ({a} : Finset (Fin r))) (fun i _ => zero_le_one.trans (o1 i)) (fun i _ _ => o1 i)
  have hP1 : 1 ≤ P := by
    simpa using prod_le_prod_of_subset_of_one_le₀ (empty_subset (univ : Finset (Fin r))) (fun i _ => zero_le_one.trans (o1 i)) (fun i _ _ => o1 i)
  have hy : ‖Y‖ ≤ ‖Z‖ * P := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have e : Y a k = (T a).val * Z a k := by simp [hZ]
    have z1 : ‖Z a k‖ ≤ ‖Z‖ := (norm_le_pi_norm (Z a) k).trans (norm_le_pi_norm Z a)
    rw [e, norm_mul, mul_comm]
    exact mul_le_mul z1 (by linarith [hs a]) (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem norm_det_eq_one_of_unitary {r : ℕ} (o : GL (Fin r) 𝕜) (h : IsUnitaryGL o) : ‖o.val.det‖ = 1 := by
  have := congrArg Matrix.det h
  rw [det_mul, det_conjTranspose, det_one] at this
  have h2 := congrArg norm this
  rw [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg o.val.det]

theorem mp_nrm {t : 𝕜} (ht : t ≠ 0) (s : ℂ) : ‖mp t s‖ = (‖t‖ ^ dd 𝕜) ^ s.re := by
  have hp : 0 < ‖t‖ ^ dd 𝕜 := pow_pos (norm_pos_iff.2 ht) _
  rw [mp, Complex.norm_exp, md, Real.rpow_def_of_pos hp]
  congr 1
  simp [mul_comm]

theorem nrm_prod {r : ℕ} (T : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (h : IsUnitaryGL o) (s : ℂ) (q : Fin r → ℂ) :
    ‖mp (dg T * o).val.det s * ∏ i, mp (T i).val (q i)‖ = ∏ i, (‖(T i).val‖ ^ dd 𝕜) ^ (s.re + (q i).re) := by
  have hd : ‖(dg T * o).val.det‖ = ∏ i, ‖(T i).val‖ := by
    rw [Units.val_mul, det_mul, norm_mul, norm_det_eq_one_of_unitary o h, mul_one]
    simp [dg, det_diagonal]
  have hne : (dg T * o).val.det ≠ 0 := by
    rw [← norm_pos_iff, hd]; exact prod_pos fun i _ => norm_pos_iff.2 (T i).ne_zero
  rw [norm_mul, mp_nrm hne, hd, norm_prod, ← prod_pow, ← Real.finsetProd_rpow _ _ (fun i _ => by positivity), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mp_nrm (T i).ne_zero, Real.rpow_add (pow_pos (norm_pos_iff.2 (T i).ne_zero) _)]

theorem integrable_inv_one_add_norm_pow_matrix [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (r l : ℕ) :
    Integrable (fun Y : Fin r → Fin l → 𝕜 => ((1 + ‖Y‖) ^ (Module.finrank ℝ (Fin r → Fin l → 𝕜) + 1))⁻¹) (muM μ r l) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : (muM μ r l).IsAddHaarMeasure := by
    unfold muM
    have : (Measure.pi fun _ : Fin l => μ).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
    infer_instance
  have := integrable_one_add_norm (E := Fin r → Fin l → 𝕜) (μ := muM μ r l) (r := ((Module.finrank ℝ (Fin r → Fin l → 𝕜) + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  refine this.congr (Eventually.of_forall fun Y => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

end GeneralLinearForms.Proofs₂.LeftMajorant
