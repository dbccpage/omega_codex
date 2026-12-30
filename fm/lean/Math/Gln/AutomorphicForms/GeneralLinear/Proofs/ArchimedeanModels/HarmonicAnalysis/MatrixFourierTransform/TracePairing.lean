import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.MatrixFourierTransform.DeterminantSmoothness

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff Nat Classical FourierTransform SchwartzMap ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TracePairingFourierBound
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def LL (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Mx n 𝕜 →L[ℝ] Mx n 𝕜 →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun v w : Mx n 𝕜 => (dd 𝕜 : ℝ) * RCLike.re (of v * of w).trace)
    (fun a b c => by
      have : of (a + b) = of a + of b := rfl
      rw [this, Matrix.add_mul, trace_add, map_add, mul_add])
    (fun r a b => by
      have : of (r • a) = r • of a := rfl
      rw [this, Matrix.smul_mul, trace_smul, RCLike.smul_re, smul_eq_mul]; ring)
    (fun a b c => by
      have : of (b + c) = of b + of c := rfl
      rw [this, Matrix.mul_add, trace_add, map_add, mul_add])
    (fun r a b => by
      have : of (r • b) = r • of b := rfl
      rw [this, Matrix.mul_smul, trace_smul, RCLike.smul_re, smul_eq_mul]; ring)).toContinuousBilinearMap

lemma tracePairing_apply₃ (v w : Mx n 𝕜) : LL n 𝕜 v w = (dd 𝕜 : ℝ) * RCLike.re (of v * of w).trace := rfl

lemma one_le_realDegree : (1 : ℝ) ≤ dd 𝕜 := by
  have : 0 < dd 𝕜 := Module.finrank_pos
  exact_mod_cast this

lemma exists_norm_le_and_sq_le_abs_LL (w : Mx n 𝕜) : ∃ v : Mx n 𝕜, ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ^ 2 ≤ |LL n 𝕜 v w| := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · have : w = 0 := by funext a; exact isEmptyElim a
    exact ⟨0, by simp [this]⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n)) (fun p => ‖w p.1 p.2‖) Finset.univ_nonempty
  have h1 : ‖w‖ ≤ ‖w p.1 p.2‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => hp (a, b) (Finset.mem_univ _)
  have h2 : ‖w p.1 p.2‖ ≤ ‖w‖ := (norm_le_pi_norm (w p.1) p.2).trans (norm_le_pi_norm w p.1)
  refine ⟨Pi.single p.2 (Pi.single p.1 (conj (w p.1 p.2))), ?_, ?_⟩
  · rw [Pi.norm_single, Pi.norm_single, RCLike.norm_conj]; exact h2
  · have ht : (of (Pi.single p.2 (Pi.single p.1 (conj (w p.1 p.2))) : Mx n 𝕜) * of w).trace = conj (w p.1 p.2) * w p.1 p.2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply]
      rw [Finset.sum_eq_single p.2, Finset.sum_eq_single p.1]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    rw [tracePairing_apply₃, ht, RCLike.conj_mul]
    have : RCLike.re (((‖w p.1 p.2‖ : ℝ) : 𝕜) ^ 2) = ‖w p.1 p.2‖ ^ 2 := by
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [this, abs_of_nonneg (by positivity)]
    calc ‖w‖ ^ 2 ≤ ‖w p.1 p.2‖ ^ 2 := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) one_le_realDegree

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma muM_haar (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (n : ℕ) : (muM μ n n).IsAddHaarMeasure := by
  unfold muM
  have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  infer_instance

lemma Fm_comp_neg_eq_fourierIntegral (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ph : Mx n 𝕜 → ℂ) (x : Mx n 𝕜) :
    MatrixFourierTransform₂ μ (fun y => ph (-y)) x = VectorFourier.fourierIntegral 𝐞 (muM μ n n) (LL n 𝕜).toLinearMap₁₂ ph x := by
  have : (muM μ n n).IsAddHaarMeasure := muM_haar μ n
  have : (muM μ n n).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  unfold MatrixFourierTransform₂ VectorFourier.fourierIntegral
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e1 : (LL n 𝕜).toLinearMap₁₂ y x = LL n 𝕜 y x := rfl
  have e2 : of (-y) = -of y := rfl
  simp only [neg_neg, e1, e2, tracePairing_apply₃, Circle.smul_def, Real.fourierChar_apply, ek, Matrix.neg_mul, trace_neg, map_neg, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast; ring

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → TwistedBumpIsFourierTransform := by
  intro _ hfm 𝕜 _ _ _ μ n β i N hSD hC hβ
  have hH : μ.IsAddHaarMeasure := hSD.1
  have : (muM μ n n).IsAddHaarMeasure := muM_haar μ n
  have hsU : tsupport β ⊆ InvertibleMatrices₃ n 𝕜 := hC.2.2
  have hbc : HasCompactSupport (bb β i) := hC.2.1.mul_right
  obtain ⟨C1, hC1, h1⟩ := osc (bb β i) ll (InvertibleMatrices₃ n 𝕜) isOpen_invertibleMatrices₂ (contDiff_bb β i hβ hsU) hbc ((tsupport_bb_subset β i).trans hsU) contDiffOn_ll N
  obtain ⟨c, hc0, h2⟩ := decay (muM μ n n) (LL n 𝕜) exists_norm_le_and_sq_le_abs_LL (tsupport β) hC.2.1 N
  refine ⟨c * C1, fun t => ?_⟩
  set ph : Mx n 𝕜 → ℂ := fun y => bb β i y * cexp (I * t * ll y) with hph
  have hts : tsupport ph ⊆ tsupport β := (tsupport_mul_subset_left).trans (tsupport_bb_subset β i)
  have hcd : ContDiff ℝ ∞ ph := by
    refine contDiff_of_contDiffAt_tsupport fun x hx => ?_
    have hU := hsU (hts hx)
    exact (contDiff_bb β i hβ hsU).contDiffAt.mul (((contDiff_cexp_I_mul t).comp_contDiffOn contDiffOn_ll).contDiffAt (isOpen_invertibleMatrices₂.mem_nhds hU))
  have hcs : HasCompactSupport ph := hbc.mul_right
  have hcs' : HasCompactSupport (fun y => ph (-y)) := hcs.comp_homeomorph (Homeomorph.neg _)
  have hcd' : ContDiff ℝ ∞ (fun y => ph (-y)) := hcd.comp contDiff_neg
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := hfm 𝕜 μ hSD n (hcs'.toSchwartzMap hcd')
  have hco : ∀ y, (hcs'.toSchwartzMap hcd') y = ph (-y) := fun y => rfl
  refine ⟨Ψ, fun y => ?_, fun x => ?_⟩
  · rw [hΨ2, hco, neg_neg, phi_eq]
  · have e : Ψ x = VectorFourier.fourierIntegral 𝐞 (muM μ n n) (LL n 𝕜).toLinearMap₁₂ ph x := by
      rw [hΨ1, ← Fm_comp_neg_eq_fourierIntegral]; rfl
    rw [e]
    calc _ ≤ c * (C1 * (1 + |t|) ^ N) := h2 ph _ hcd hts (h1 t) x
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.TracePairingFourierBound
