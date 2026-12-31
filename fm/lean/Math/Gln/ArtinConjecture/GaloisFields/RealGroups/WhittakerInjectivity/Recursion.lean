import Gln.ArtinConjecture.GaloisFields.RealGroups.WhittakerInjectivity.FinitenessStep
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5_l2c
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

instance isEmpty_Hi (N : ℕ) : IsEmpty (UpperColumnIndex N N) :=
  ⟨fun t => by have h1 := t.2; have h2 := t.1.1.2.isLt; omega⟩

theorem UH_top_eq_one (y : UpperColumnIndex N N → ℝ) : UpperColumnUnipotent N y = 1 := by
  ext a c; rw [UH_apply_eq_ite, Matrix.one_apply]
  split_ifs with h h' <;> first | rfl | (exfalso; have := c.isLt; omega)

theorem columnUnipotent_zero₂ (d : Fin 0 → ℝ) : uc (N := N) 0 d = 1 := by rw [uc, Ec_of_empty_column, add_zero]

def e0 : UpperColumnIndex N 0 ≃ StrictUpperIndex₂ N := Equiv.subtypeUnivEquiv (fun s => Nat.zero_le _)

theorem twistedConj_unipotent_mul (b : StrictUpperIndex₂ N → ℝ) (a : Matrix (Fin N) (Fin N) ℂ) :
    T (ArtinGalois.EllipticWhittakerLocal.uB b * a) = a⁻¹ * ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) * a.map conj := by
  unfold T; rw [Matrix.mul_inv_rev, Matrix.map_mul]; simp only [Matrix.mul_assoc]

theorem UH_zero_arrowCongr_e0 (b : StrictUpperIndex₂ N → ℝ) :
    UpperColumnUnipotent 0 ((MeasurableEquiv.arrowCongr' (e0 (N := N)).symm (MeasurableEquiv.refl ℝ)) b) = ArtinGalois.EllipticWhittakerLocal.uB b := by
  unfold UpperColumnUnipotent; congr 1

section
variable {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {ψ : AddChar ℂ Circle} {κ : ℕ} {C : ℝ}

theorem G_top (x : Matrix (Fin N) (Fin N) ℂ) : G Φ ψ N x = TransportedFunction Φ x := by
  unfold G
  rw [integral_unique, UH_top_eq_one, Matrix.one_mul, chi_one, mul_one]
  simp [Measure.real, MeasureTheory.volume_pi]

theorem G0_eq (a : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.EllipticWhittakerLocal.WPhiInf ψ (fun s => Φ (a⁻¹ * s * a.map conj)) = G Φ ψ 0 a := by
  have hmp := volume_preserving_arrowCongr' (e0 (N := N)).symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have h := hmp.integral_comp' (fun y : UpperColumnIndex N 0 → ℝ => TransportedFunction Φ (UpperColumnUnipotent 0 y * a) * chi ψ (UpperColumnUnipotent 0 y))
  unfold G
  rw [← h]
  unfold ArtinGalois.EllipticWhittakerLocal.WPhiInf
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  simp only
  rw [UH_zero_arrowCongr_e0]
  unfold TransportedFunction chi sd
  rw [twistedConj_unipotent_mul]
  rfl

theorem unipotentNormIntegral_zero_lt_top (hN : 0 < N) (hκ : N * N < κ) (hI : ArtinGalois.EllipticWhittakerLocal.UnipotentOrbitIntegrableOfDecay) {a : Matrix (Fin N) (Fin N) ℂ}
    (ha : IsUnit a.det) : UnipotentNormIntegral κ 0 a < ∞ := by
  let Φ0 : Matrix (Fin N) (Fin N) ℂ → ℂ := fun s => (((max (ArtinGalois.KA.entrywiseNorm s) 1) ^ κ)⁻¹ : ℝ)
  have hc : Continuous Φ0 := Complex.continuous_ofReal.comp
    (((cont_mnorm.max continuous_const).pow κ).inv₀ fun s => (pow_pos (lt_max_of_lt_right one_pos) κ).ne')
  have hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ0 s‖ ≤ 1 * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := by
    intro s hs
    have h1 := one_le_mnorm hN hs
    show ‖((((max (ArtinGalois.KA.entrywiseNorm s) 1) ^ κ)⁻¹ : ℝ) : ℂ)‖ ≤ 1 * _
    rw [Complex.norm_real, one_mul, max_eq_left h1, Real.rpow_neg (by linarith), Real.rpow_natCast,
      Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (by linarith) κ))]
  have hint := hI N κ Φ0 1 hN hκ hc hdec a ha
  have hfin : ∫⁻ b, ‖Φ0 (a⁻¹ * ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) * a.map conj)‖ₑ < ∞ := hint.2
  have hmp := volume_preserving_arrowCongr' (e0 (N := N)).symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have h := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun y : UpperColumnIndex N 0 → ℝ => ENNReal.ofReal (InverseNormPower κ (UpperColumnUnipotent 0 y * a)))
  unfold UnipotentNormIntegral
  rw [← h]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun b => ?_)) hfin
  rw [UH_zero_arrowCongr_e0, ← ofReal_norm, ← twistedConj_unipotent_mul]
  simp only [Φ0, Complex.norm_real]
  rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (le_max_of_le_right zero_le_one) κ))]
  rfl

theorem Eh_lt_top_of_unipotentOrbitIntegrable (hN : 0 < N) (hκ : N * N < κ) (hI : ArtinGalois.EllipticWhittakerLocal.UnipotentOrbitIntegrableOfDecay) :
    ∀ j : ℕ, j ≤ N → ∀ x : Matrix (Fin N) (Fin N) ℂ, IsUnit x.det → UnipotentNormIntegral κ j x < ∞ := by
  intro j
  induction j with
  | zero => intro _ x hx; exact unipotentNormIntegral_zero_lt_top hN hκ hI hx
  | succ j ih => intro hj x hx; exact Eh_succ_lt_top hN j (by omega) hx (ih (by omega) x hx)

theorem contAt_G (hN : 0 < N) (hΦ : Continuous Φ)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (hψ : Continuous ψ) (j : ℕ) {x0 : Matrix (Fin N) (Fin N) ℂ} (hx0 : IsUnit x0.det) (hE : UnipotentNormIntegral κ j x0 < ∞) :
    ContinuousAt (G Φ ψ j) x0 := by
  have hopen : ∀ᶠ x in 𝓝 x0, IsUnit x.det := by
    have : IsOpen {x : Matrix (Fin N) (Fin N) ℂ | IsUnit x.det} := by
      simp_rw [isUnit_iff_ne_zero]; exact isOpen_ne_fun (continuous_id.matrix_det) continuous_const
    exact this.mem_nhds hx0
  have hk0 : IsUnit (x0⁻¹ * x0).det := by rw [Matrix.nonsing_inv_mul _ hx0, det_one]; exact isUnit_one
  have hq : ContinuousAt (fun x => Q (x0⁻¹ * x) ^ κ) x0 := by
    have h1 : ContinuousAt (fun x : Matrix (Fin N) (Fin N) ℂ => x0⁻¹ * x) x0 :=
      (continuous_const.mul continuous_id).continuousAt
    have h2 : ContinuousAt (fun k : Matrix (Fin N) (Fin N) ℂ => Q k) (x0⁻¹ * x0) := by
      have hinv : ContinuousAt (fun k : Matrix (Fin N) (Fin N) ℂ => (k.map conj)⁻¹) (x0⁻¹ * x0) :=
        (contAt_inv (ArtinGaloisProofs.a5_l2asm2.det_conj hk0)).comp (f := fun k : Matrix (Fin N) (Fin N) ℂ => k.map conj)
          (x := x0⁻¹ * x0) (continuous_id.matrix_map Complex.continuous_conj).continuousAt
      unfold Q
      exact cont_mnorm.continuousAt.mul (cont_mnorm.continuousAt.comp hinv)
    exact (h2.comp h1).pow κ
  have hev : ∀ᶠ x in 𝓝 x0, Q (x0⁻¹ * x) ^ κ < Q (x0⁻¹ * x0) ^ κ + 1 :=
    hq.eventually (gt_mem_nhds (lt_add_one _))
  set K := Q (x0⁻¹ * x0) ^ κ + 1 with hK
  have hK0 : 0 ≤ K := by rw [hK]; have := pow_nonneg (Q_nonneg (x0⁻¹ * x0)) κ; linarith
  unfold G
  refine continuousAt_of_dominated (bound := fun y => (max C 0 * K) * InverseNormPower κ (UpperColumnUnipotent j y * x0)) ?_ ?_
    (integrable_inverseNormPower j hx0 hE _ (mul_nonneg (le_max_right _ _) hK0)) ?_
  · exact hopen.mono fun x hx => ((continuous_transportedFunction_comp hΦ ((continuous_upperColumnUnipotent j).mul continuous_const)
      (fun y => isUnit_det_upperColumnUnipotent_mul j y hx)).mul ((cont_chi hψ).comp (continuous_upperColumnUnipotent j))).aestronglyMeasurable
  · refine (hopen.and hev).mono fun x ⟨hx, hqx⟩ => ae_of_all _ fun y => ?_
    have hk : IsUnit (x0⁻¹ * x).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hx0.ringInverse.mul hx
    have he : UpperColumnUnipotent j y * x = UpperColumnUnipotent j y * x0 * (x0⁻¹ * x) := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hx0]
    rw [norm_mul, norm_chi, mul_one]
    refine (norm_transportedFunction_le hN κ hdec (isUnit_det_upperColumnUnipotent_mul j y hx)).trans ?_
    rw [he, mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    refine (Dr_mul_le hN κ (isUnit_det_upperColumnUnipotent_mul j y hx0) hk).trans ?_
    exact mul_le_mul_of_nonneg_right hqx.le (zero_le_Dr _ _)
  · exact ae_of_all _ fun y => ((continuousAt_transportedFunction hΦ (isUnit_det_upperColumnUnipotent_mul j y hx0)).comp
      (continuous_const.mul continuous_id).continuousAt).mul continuousAt_const

theorem G_rec (hN : 0 < N) (hΦ : Continuous Φ) (hψ : Continuous ψ)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (j : ℕ) (hj : j < N) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) (hE : UnipotentNormIntegral κ j x < ∞) :
    G Φ ψ j x = ∫ d : Fin j → ℝ, G Φ ψ (j + 1) (uc j d * x) * chi ψ (uc (N := N) j d) := by
  have hint := integrable_G (ψ := ψ) hN hΦ hψ hdec j hx hE
  have hmp := mergeE_mp (N := N) j hj
  have h := hmp.integral_comp' (fun y => TransportedFunction Φ (UpperColumnUnipotent j y * x) * chi ψ (UpperColumnUnipotent j y))
  have hint2 : Integrable (fun p => TransportedFunction Φ (UpperColumnUnipotent j (mergeE j hj p) * x) * chi ψ (UpperColumnUnipotent j (mergeE j hj p)))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb (mergeE j hj).measurableEmbedding).2 hint
  unfold G
  rw [← h, integral_prod _ hint2]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [mergeE_apply, chi_merge, UH_merge_eq_mul_uc, Matrix.mul_assoc, mul_assoc]

theorem G_zero (hN : 0 < N) (hΦ : Continuous Φ) (hψ : Continuous ψ)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) (hE : UnipotentNormIntegral κ 0 x < ∞) : G Φ ψ 0 x = G Φ ψ 1 x := by
  rw [G_rec hN hΦ hψ hdec 0 hN hx hE, integral_unique, columnUnipotent_zero₂, Matrix.one_mul, chi_one, mul_one]
  simp [Measure.real, MeasureTheory.volume_pi]

end

end ArtinGaloisProofs.a5_l2c
