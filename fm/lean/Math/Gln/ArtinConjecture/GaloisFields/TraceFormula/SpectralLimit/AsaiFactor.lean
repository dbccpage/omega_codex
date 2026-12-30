import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.GaussianDecay
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section scaledShiftDatum
variable {B : Base}

def scaledShiftDatum {m : ℕ} (d : Fin m → B.P → ℂ) (c : ℂ) (u : Fin m → ℂ) : B.P → ℂ :=
  fun p => ∑ a, d a p * (nm p : ℂ) ^ (-(c * u a))

theorem sum_sh_eq {m : ℕ} (d : Fin m → B.P → ℂ) (u : Fin m → ℂ) : (∑ a, sh (d a) (u a)) = scaledShiftDatum d 1 u := by
  funext p; simp [scaledShiftDatum, sh, Finset.sum_apply]

theorem sum_sh_neg_eq {m : ℕ} (d : Fin m → B.P → ℂ) (u : Fin m → ℂ) : (∑ a, sh (d a) (-u a)) = scaledShiftDatum d (-1) u := by
  funext p; simp [scaledShiftDatum, sh, Finset.sum_apply]

theorem primeNorm_rpow_neg_antitone (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) {x y : ℝ} (h : x ≤ y) : (nm p : ℝ) ^ (-y) ≤ (nm p : ℝ) ^ (-x) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast primeNorm_pos_of_ax hB p) (by linarith)

theorem scaledShiftDatum_norm (hB : B.toPlaces.HasBoundedNormMultiplicity) {m : ℕ} (d : Fin m → B.P → ℂ) (Kd : ℝ) (hd : ∀ a p, ‖d a p‖ ≤ Kd)
    (c : ℂ) (u : Fin m → ℂ) (σ : ℝ) (hu : ∀ a, σ ≤ (c * u a).re) (p : B.P) :
    ‖scaledShiftDatum d c u p‖ ≤ m * Kd * (nm p : ℝ) ^ (-σ) := by
  unfold scaledShiftDatum
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ (Finset.univ : Finset (Fin m)), ‖d a p * (nm p : ℂ) ^ (-(c * u a))‖ ≤ Kd * (nm p : ℝ) ^ (-σ) := by
    intro a _
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (primeNorm_pos_of_ax hB p)]
    exact mul_le_mul (hd a p) (by simpa using primeNorm_rpow_neg_antitone hB p (hu a)) (by positivity)
      ((norm_nonneg _).trans (hd a p))
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem differentiable_update_apply {m : ℕ} (u : Fin m → ℂ) (k a : Fin m) : Differentiable ℂ fun z => Function.update u k z a := by
  rcases eq_or_ne a k with rfl | h
  · simpa using differentiable_id
  · simpa [Function.update_of_ne h] using differentiable_const (u a)

theorem scaledShiftDatum_diff (hB : B.toPlaces.HasBoundedNormMultiplicity) {m : ℕ} (d : Fin m → B.P → ℂ) (c : ℂ) (u : Fin m → ℂ) (k : Fin m) (p : B.P) :
    Differentiable ℂ fun z => scaledShiftDatum d c (Function.update u k z) p := by
  unfold scaledShiftDatum
  refine Differentiable.fun_sum fun a _ => (differentiable_const _).mul fun z => ?_
  refine DifferentiableAt.const_cpow (((differentiable_update_apply u k a).const_mul c).neg z) (Or.inl ?_)
  exact_mod_cast (primeNorm_pos_of_ax hB p).ne'

theorem scaledShiftDatum_cont (hB : B.toPlaces.HasBoundedNormMultiplicity) {m : ℕ} (d : Fin m → B.P → ℂ) (c : ℂ) (p : B.P) :
    Continuous fun u : Fin m → ℂ => scaledShiftDatum d c u p := by
  unfold scaledShiftDatum
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  refine Continuous.const_cpow ((continuous_const.mul (continuous_apply a)).neg) (Or.inl ?_)
  exact_mod_cast (primeNorm_pos_of_ax hB p).ne'

theorem asaiProduct_one_eq_exp (b : B.P → ℂ) : Apm 1 b = exp (∑' p, mu p * b p / (Real.sqrt (deg p) : ℂ) + pr b b / 2) := by
  unfold Apm; simp

theorem mu_term_le (b : ℂ) (p : B.P) : ‖mu p * b / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖b‖ := by
  have hmu : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have hsq : 1 ≤ ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : (1 : ℝ) ≤ deg p := by unfold deg; exact_mod_cast p.1.2.2.pos
    exact Real.one_le_sqrt.mpr this
  rw [norm_div, norm_mul]
  calc ‖mu p‖ * ‖b‖ / ‖((Real.sqrt (deg p) : ℝ) : ℂ)‖ ≤ ‖mu p‖ * ‖b‖ := div_le_self (by positivity) hsq
    _ ≤ ‖b‖ := by nlinarith [norm_nonneg b]

end scaledShiftDatum

section apm
variable {B : Base}

theorem asaiProduct_bounded_continuous_differentiableOn (hB : B.toPlaces.HasBoundedNormMultiplicity) {m : ℕ} (d : Fin m → B.P → ℂ) (Kd : ℝ) (hKd : 0 ≤ Kd)
    (hd : ∀ a p, ‖d a p‖ ≤ Kd)
    (c : ℂ) (σ₀ : ℝ) (hσ : 1 < σ₀) :
    (∃ Ca, ∀ u : Fin m → ℂ, (∀ a, σ₀ ≤ (c * u a).re) → ‖Apm 1 (scaledShiftDatum d c u)‖ ≤ Ca) ∧
    ContinuousOn (fun u => Apm 1 (scaledShiftDatum d c u)) {u | ∀ a, σ₀ ≤ (c * u a).re} ∧
    ∀ (u : Fin m → ℂ) (k : Fin m), (∀ a, a ≠ k → σ₀ ≤ (c * u a).re) →
      DifferentiableOn ℂ (fun z => Apm 1 (scaledShiftDatum d c (Function.update u k z))) {z | σ₀ < (c * z).re} := by
  have hsn := summable_primeNorm_rpow_neg_of_one_lt hB σ₀ hσ
  set Q : ℝ := m * Kd
  have hQ : 0 ≤ Q := by positivity
  have hnb : ∀ p, (nm p : ℝ) ^ (-σ₀) ≤ 1 :=
    fun p => Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primeNorm_pos_of_ax hB p) (by linarith)
  have hb : ∀ u : Fin m → ℂ, (∀ a, σ₀ ≤ (c * u a).re) → ∀ p, ‖scaledShiftDatum d c u p‖ ≤ Q * (nm p : ℝ) ^ (-σ₀) :=
    fun u hu p => scaledShiftDatum_norm hB d Kd hd c u σ₀ hu p
  have hA : ∀ u : Fin m → ℂ, (∀ a, σ₀ ≤ (c * u a).re) → ∀ p,
      ‖mu p * scaledShiftDatum d c u p / (Real.sqrt (deg p) : ℂ)‖ ≤ Q * (nm p : ℝ) ^ (-σ₀) :=
    fun u hu p => (mu_term_le _ p).trans (hb u hu p)
  have hP : ∀ u : Fin m → ℂ, (∀ a, σ₀ ≤ (c * u a).re) → ∀ p,
      ‖scaledShiftDatum d c u p * scaledShiftDatum d c u (bar p)‖ ≤ Q * Q * (nm p : ℝ) ^ (-σ₀) := by
    intro u hu p
    rw [norm_mul]
    have h2 := hb u hu (bar p); rw [primeNorm_conjugate_of_ax hB] at h2
    calc ‖scaledShiftDatum d c u p‖ * ‖scaledShiftDatum d c u (bar p)‖ ≤ (Q * (nm p : ℝ) ^ (-σ₀)) * (Q * (nm p : ℝ) ^ (-σ₀)) :=
          mul_le_mul (hb u hu p) h2 (norm_nonneg _) (by have := hnb p; positivity)
      _ ≤ Q * Q * (nm p : ℝ) ^ (-σ₀) := by
          have h0 : 0 ≤ (nm p : ℝ) ^ (-σ₀) := by positivity
          have := mul_le_mul_of_nonneg_left (hnb p) (mul_nonneg (mul_nonneg hQ hQ) h0)
          calc Q * (nm p : ℝ) ^ (-σ₀) * (Q * (nm p : ℝ) ^ (-σ₀)) = Q * Q * (nm p : ℝ) ^ (-σ₀) * (nm p : ℝ) ^ (-σ₀) := by ring
            _ ≤ Q * Q * (nm p : ℝ) ^ (-σ₀) * 1 := this
            _ = _ := by ring
  have hsA := hsn.mul_left Q
  have hsP := hsn.mul_left (Q * Q)
  refine ⟨⟨Real.exp (∑' p : B.P, Q * (nm p : ℝ) ^ (-σ₀) + (∑' p : B.P, Q * Q * (nm p : ℝ) ^ (-σ₀)) / 2),
    fun u hu => ?_⟩, ?_, ?_⟩
  · rw [asaiProduct_one_eq_exp]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ((norm_add_le _ _).trans ?_))
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    · exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hA u hu) hsA)).trans
        (Summable.tsum_le_tsum (hA u hu) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hA u hu) hsA) hsA)
    · unfold pr
      exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hP u hu) hsP)).trans
        (Summable.tsum_le_tsum (hP u hu) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hP u hu) hsP) hsP)
  · have e : (fun u => Apm 1 (scaledShiftDatum d c u)) = fun u => exp (∑' p, mu p * scaledShiftDatum d c u p / (Real.sqrt (deg p) : ℂ) +
        (∑' p, scaledShiftDatum d c u p * scaledShiftDatum d c u (bar p)) / 2) := by
      funext u; rw [asaiProduct_one_eq_exp]; rfl
    rw [e]
    refine ContinuousOn.cexp (ContinuousOn.add ?_ (ContinuousOn.div_const ?_ 2))
    · exact continuousOn_tsum (fun p => ((continuous_const.mul (scaledShiftDatum_cont hB d c p)).div_const _).continuousOn)
        hsA (fun p u hu => hA u hu p)
    · exact continuousOn_tsum (fun p => ((scaledShiftDatum_cont hB d c p).mul (scaledShiftDatum_cont hB d c (bar p))).continuousOn)
        hsP (fun p u hu => hP u hu p)
  · intro u k hu
    have hU : IsOpen {z : ℂ | σ₀ < (c * z).re} :=
      isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul continuous_id))
    have hin : ∀ z ∈ {z : ℂ | σ₀ < (c * z).re}, ∀ a, σ₀ ≤ (c * Function.update u k z a).re := by
      intro z hz a
      rcases eq_or_ne a k with rfl | ha
      · simp only [Function.update_self]; exact hz.le
      · rw [Function.update_of_ne ha]; exact hu a ha
    have e : (fun z => Apm 1 (scaledShiftDatum d c (Function.update u k z))) = fun z =>
        exp (∑' p, mu p * scaledShiftDatum d c (Function.update u k z) p / (Real.sqrt (deg p) : ℂ) +
          (∑' p, scaledShiftDatum d c (Function.update u k z) p * scaledShiftDatum d c (Function.update u k z) (bar p)) / 2) := by
      funext z; rw [asaiProduct_one_eq_exp]; rfl
    rw [e]
    refine DifferentiableOn.cexp (DifferentiableOn.add ?_ (DifferentiableOn.div_const ?_ 2))
    · exact differentiableOn_tsum_of_summable_norm hsA
        (fun p => (((differentiable_const _).mul (scaledShiftDatum_diff hB d c u k p)).div_const _).differentiableOn)
        hU (fun p z hz => hA _ (hin z hz) p)
    · exact differentiableOn_tsum_of_summable_norm hsP
        (fun p => ((scaledShiftDatum_diff hB d c u k p).mul (scaledShiftDatum_diff hB d c u k (bar p))).differentiableOn)
        hU (fun p z hz => hP _ (hin z hz) p)

end apm

end ArtinGaloisProofs.SpectralSideMean
