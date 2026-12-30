import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.BoundedLaurentPolynomials
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs

def koikeKernelSU {n : ℕ} (y y' : Fin n → ℂ) (θ : Fin (2 * n) → ℝ) : ℂ :=
  (∏ i, ∏ j, (1 - y i * y' j)) / ((∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * y i)) *
    ∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * y' i))

def littlewoodKernel {n : ℕ} (y : Fin n → ℂ) (θ : Fin n → ℝ) : ℂ :=
  (∏ i, ∏ j ∈ Ioi i, (1 - y i * y j)) / (∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i))

set_option maxHeartbeats 800000 in
theorem hasSum_koike_weighted (n : ℕ) (y y' : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) (hy' : ∀ i, ‖y' i‖ < 1)
    (G : (Fin (2 * n) → ℝ) → ℂ) (hG : Continuous G) (M : ℝ) (hM : ∀ θ, ‖G θ‖ ≤ M) :
    HasSum (fun p : UnitaryLift.Dom n × UnitaryLift.Dom n => SymplecticTransfer.schur p.1.1 y * SymplecticTransfer.schur p.2.1 y' *
        ∫ θ, G θ * (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ) ∂nu (2 * n))
      (∫ θ, G θ * (koikeKernelSU y y' θ * wSU n θ) ∂nu (2 * n)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set r := max ‖y‖ ‖y'‖ with hr
  have hyr : ∀ i, ‖y i‖ ≤ r := fun i => (norm_le_pi_norm y i).trans (le_max_left _ _)
  have hyr' : ∀ i, ‖y' i‖ ≤ r := fun i => (norm_le_pi_norm y' i).trans (le_max_right _ _)
  have hr1 : r < 1 := max_lt ((pi_norm_lt_iff one_pos).2 hy) ((pi_norm_lt_iff one_pos).2 hy')
  have r0 : 0 ≤ r := (norm_nonneg y).trans (le_max_left _ _)
  set r' := (r + 1) / 2 with hr'
  have h2 : r < r' := by rw [hr']; linarith
  have h3 : r' < 1 := by rw [hr']; linarith
  have p' : 0 < r' := r0.trans_lt h2
  obtain ⟨ρ, hρ1, hρN⟩ := exists_rho (2 * n + 1) h3
  have hρρ : ρ ≤ ρ ^ (2 * n + 1) := le_self_pow₀ hρ1.le (by omega)
  have hq1 : ρ * r' < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρρ p'.le) hρN
  obtain ⟨C₀, C₀0, hC₀⟩ := schur_bd_y n r0 h2 h3.le
  obtain ⟨C₂, C₂0, hC₂⟩ := schur_mix_bd n hρ1
  set K : ℝ := M * (C₂ * C₀ * C₀ * ((2 * n + 1).factorial : ℝ) ^ 2) with hK
  set F : UnitaryLift.Dom n × UnitaryLift.Dom n → (Fin (2 * n) → ℝ) → ℂ := fun p θ =>
    G θ * (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * SymplecticTransfer.schur p.1.1 y * SymplecticTransfer.schur p.2.1 y' * wSU n θ)
    with hF
  set bd : UnitaryLift.Dom n × UnitaryLift.Dom n → ℝ := fun p =>
    K * (∏ i, (ρ * r') ^ p.1.1 i) * ∏ i, (ρ ^ (2 * n + 1) * r') ^ p.2.1 i with hbd
  have hFb : ∀ p θ, ‖F p θ‖ ≤ bd p := by
    rintro ⟨μ, ν⟩ θ
    simp only [hF, hbd, norm_mul]
    have a1 := hC₂ μ ν _ (norm_snocInvProd_torusExp θ)
    have a2 := hC₀ μ y hyr
    have a3 := hC₀ ν y' hyr'
    have a4 := norm_normSq_alternant_snocInvProd_le θ
    have a5 := hM θ
    calc _ ≤ M * ((C₂ * ((∏ i, ρ ^ μ.1 i) * (∏ i, ρ ^ ν.1 i) ^ (2 * n + 1))) * (C₀ * ∏ i, r' ^ μ.1 i) *
          (C₀ * ∏ i, r' ^ ν.1 i) * ((2 * n + 1).factorial : ℝ) ^ 2) :=
          mul_le_mul a5 (mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) a3
            (norm_nonneg _) (by positivity)) a4 (norm_nonneg _) (by positivity)) (by positivity) hM0
      _ = _ := by
          simp only [hK, mul_zpow, Finset.prod_mul_distrib, ← Finset.prod_pow, zpow_pow_comm]
          ring
  have hbd_s : Summable bd := by
    have s1 := summable_dom n (mul_nonneg (one_pos.trans hρ1).le p'.le) hq1
    have s2 := summable_dom n (mul_nonneg (by positivity) p'.le) hρN
    exact (s1.mul_left K).mul_of_nonneg s2 (fun μ => by positivity) (fun ν => by positivity)
  have hlim : ∀ θ, HasSum (fun p => F p θ) (G θ * (koikeKernelSU y y' θ * wSU n θ)) := by
    intro θ
    have := UnitaryLift.stKoike n (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) y y' (snocInvProd_torusExp_ne_zero θ) fun a i => by
      rw [norm_mul, norm_mul, norm_inv, norm_snocInvProd_torusExp θ a]; simp [hy i, hy' i]
    have := (this.mul_right (wSU n θ)).mul_left (G θ)
    simp only [koikeKernelSU]
    refine this.congr_fun fun p => ?_
    simp only [hF] <;> ring
  have hmeas : ∀ p, AEStronglyMeasurable (F p) (nu (2 * n)) := by
    rintro ⟨μ, ν⟩
    exact (hG.mul ((((cont_schurSU (μ, ν)).mul continuous_const).mul continuous_const).mul
      (continuous_normSq_alternant_snocInvProd n))).aestronglyMeasurable
  have hsum := hasSum_integral_of_dominated_convergence (μ := nu (2 * n)) (fun p _ => bd p) hmeas
    (fun p => Eventually.of_forall (hFb p)) (Eventually.of_forall fun _ => hbd_s)
    (integrable_const _) (Eventually.of_forall hlim)
  refine hsum.congr_fun fun p => ?_
  have e : ∀ θ, F p θ = (SymplecticTransfer.schur p.1.1 y * SymplecticTransfer.schur p.2.1 y') *
      (G θ * (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ)) := fun θ => by simp only [hF]; ring
  simp only [e, integral_const_mul]

theorem hasSum_littlewood_weighted (n : ℕ) (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1)
    (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) (M : ℝ) (hM : ∀ θ, ‖G θ‖ ≤ M) :
    HasSum (fun μ : UnitaryLift.Dom n => SymplecticTransfer.schur μ.1 y *
        ∫ θ, G θ * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ) ∂nu n)
      (∫ θ, G θ * (littlewoodKernel y θ * wSp n θ) ∂nu n) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set r := ‖y‖ with hr
  have hyr : ∀ i, ‖y i‖ ≤ r := fun i => norm_le_pi_norm y i
  have hr1 : r < 1 := (pi_norm_lt_iff one_pos).2 hy
  have r0 : 0 ≤ r := norm_nonneg y
  set r' := (r + 1) / 2 with hr'
  have h2 : r < r' := by rw [hr']; linarith
  have h3 : r' < 1 := by rw [hr']; linarith
  have p' : 0 < r' := r0.trans_lt h2
  obtain ⟨ρ, hρ1, hρN⟩ := exists_rho 1 h3
  rw [pow_one] at hρN
  obtain ⟨C₀, C₀0, hC₀⟩ := schur_bd_y n r0 h2 h3.le
  obtain ⟨C₁, C₁0, hC₁⟩ := symplecticCharacter_bd n hρ1
  set K : ℝ := M * (C₁ * C₀ * ((n.factorial : ℝ) * 2 ^ n) ^ 2) with hK
  set F : UnitaryLift.Dom n → (Fin n → ℝ) → ℂ := fun μ θ =>
    G θ * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * SymplecticTransfer.schur μ.1 y * wSp n θ) with hF
  set bd : UnitaryLift.Dom n → ℝ := fun μ => K * ∏ i, (ρ * r') ^ μ.1 i with hbd
  have hFb : ∀ μ θ, ‖F μ θ‖ ≤ bd μ := by
    intro μ θ
    simp only [hF, hbd, norm_mul]
    have a1 := hC₁ μ _ fun a => (norm_symplecticEigenvalues θ a).le
    have a2 := hC₀ μ y hyr
    have a4 := bd_wSp' θ
    have a5 := hM θ
    calc _ ≤ M * ((C₁ * ∏ i, ρ ^ μ.1 i) * (C₀ * ∏ i, r' ^ μ.1 i) * ((n.factorial : ℝ) * 2 ^ n) ^ 2) :=
          mul_le_mul a5 (mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) a4
            (norm_nonneg _) (by positivity)) (by positivity) hM0
      _ = _ := by simp only [hK, mul_zpow, Finset.prod_mul_distrib] <;> ring
  have hbd_s : Summable bd :=
    (summable_dom n (mul_nonneg (one_pos.trans hρ1).le p'.le) hρN).mul_left K
  have hlim : ∀ θ, HasSum (fun μ => F μ θ) (G θ * (littlewoodKernel y θ * wSp n θ)) := by
    intro θ
    have := UnitaryLift.symplecticCauchyIdentity_holds n (symplecticTorusUnits θ) y fun a i => by rw [norm_mul, norm_symplecticEigenvalues θ a, one_mul]; exact hy i
    have := (this.mul_right (wSp n θ)).mul_left (G θ)
    simp only [littlewoodKernel]
    refine this.congr_fun fun μ => ?_
    simp only [hF] <;> ring
  have hmeas : ∀ μ, AEStronglyMeasurable (F μ) (nu n) := by
    intro μ
    exact (hG.mul (((cont_symplecticCharacter_t μ).mul continuous_const).mul (cont_wSp' n))).aestronglyMeasurable
  have hsum := hasSum_integral_of_dominated_convergence (μ := nu n) (fun μ _ => bd μ) hmeas
    (fun μ => Eventually.of_forall (hFb μ)) (Eventually.of_forall fun _ => hbd_s)
    (integrable_const _) (Eventually.of_forall hlim)
  refine hsum.congr_fun fun μ => ?_
  have e : ∀ θ, F μ θ = SymplecticTransfer.schur μ.1 y * (G θ * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ)) := fun θ => by
    simp only [hF]; ring
  simp only [e, integral_const_mul]

end ArtinGaloisProofs.a12_l7n_triv7
