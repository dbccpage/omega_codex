import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.MixedSchurBound
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AutomorphicAnalyticInputs

theorem continuous_snocInvProd_torusExp (n : ℕ) : Continuous fun θ : Fin (2 * n) → ℝ => ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_last]
    refine Continuous.inv₀ (continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_torusExp) fun θ => ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => torusExp_ne_zero θ i
  · simp only [ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_castSucc]
    exact (continuous_apply i).comp continuous_torusExp

def zD (n : ℕ) : UnitaryLift.Dom n := ⟨0, antitone_const, by simp [SymplecticTransfer.lastZ]⟩

theorem norm_alternantA_zero_le_factorial {N : ℕ} (t : Fin N → ℂ) (ht : ∀ a, ‖t a‖ = 1) :
    ‖weylNumeratorGL (0 : Fin N → ℤ) t‖ ≤ N.factorial := by
  have := WhittakerFunctionals.det_rows (A := Matrix.of fun i j : Fin N => t j ^ ((0 : Fin N → ℤ) i + N - 1 - i.val))
    (B := fun _ => 1) fun i j => by simp [norm_zpow, ht]
  unfold weylNumeratorGL
  simpa using this

theorem exists_rho (N : ℕ) {r' : ℝ} (h : r' < 1) : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ N * r' < 1 := by
  have h1 : Tendsto (fun x : ℝ => x ^ N * r') (𝓝[>] 1) (𝓝 (1 ^ N * r')) :=
    (((continuous_pow N).mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, one_mul] at h1
  exact ((h1.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists.imp fun ρ h => ⟨h.2, h.1⟩

theorem zpow_pow_comm (ρ : ℝ) (k : ℤ) (N : ℕ) : (ρ ^ k) ^ N = (ρ ^ N) ^ k := by
  rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]

theorem summable_dom (n : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Summable fun μ : UnitaryLift.Dom n => ∏ i, q ^ μ.1 i := by
  refine (UnitaryLift.KoikeCauchyDeterminant.summable_polynomialGeometricBound (n := n) 0 q0 q1).congr fun μ => ?_
  simp [UnitaryLift.KoikeCauchyDeterminant.PolynomialGeometricBound]

theorem dominantWeight_eq_zero_iff {n : ℕ} (μ : UnitaryLift.Dom n) : μ.1 = 0 ↔ μ = zD n := by
  constructor
  · intro h; exact Subtype.ext h
  · rintro rfl; rfl

theorem torusSU (n : ℕ) (y y' : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) (hy' : ∀ i, ‖y' i‖ < 1) :
    ∫ θ, (∏ i, ∏ j, (1 - y i * y' j)) / ((∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * y i)) *
        ∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * y' i)) *
      (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) ∂nu (2 * n) =
      (((2 * n + 1).factorial : ℕ) : ℂ) := by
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
  set K : ℝ := C₂ * C₀ * C₀ * ((2 * n + 1).factorial : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set w : (Fin (2 * n) → ℝ) → ℂ := fun θ =>
    (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) with hw
  have hwc : Continuous w := by
    have : Continuous fun θ : Fin (2 * n) → ℝ => weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) := by
      simp only [alternantA_eq_alt_add_rho]
      exact continuous_iff_continuousAt.2 fun θ => (alt_contAt _ (snocInvProd_torusExp_ne_zero θ)).comp
        (f := fun θ : Fin (2 * n) → ℝ => ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) (continuous_snocInvProd_torusExp n).continuousAt
    exact continuous_ofReal.comp ((continuous_norm.comp this).pow 2)
  have hwb : ∀ θ, ‖w θ‖ ≤ ((2 * n + 1).factorial : ℝ) ^ 2 := by
    intro θ
    simp only [hw, norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_alternantA_zero_le_factorial _ (norm_snocInvProd_torusExp θ)) 2
  set F : UnitaryLift.Dom n × UnitaryLift.Dom n → (Fin (2 * n) → ℝ) → ℂ := fun p θ =>
    SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * SymplecticTransfer.schur p.1.1 y * SymplecticTransfer.schur p.2.1 y' * w θ with hF
  set bd : UnitaryLift.Dom n × UnitaryLift.Dom n → ℝ := fun p =>
    K * (∏ i, (ρ * r') ^ p.1.1 i) * ∏ i, (ρ ^ (2 * n + 1) * r') ^ p.2.1 i with hbd
  have hFb : ∀ p θ, ‖F p θ‖ ≤ bd p := by
    rintro ⟨μ, ν⟩ θ
    simp only [hF, hbd, norm_mul]
    have a1 := hC₂ μ ν _ (norm_snocInvProd_torusExp θ)
    have a2 := hC₀ μ y hyr
    have a3 := hC₀ ν y' hyr'
    have a4 := hwb θ
    calc _ ≤ (C₂ * ((∏ i, ρ ^ μ.1 i) * (∏ i, ρ ^ ν.1 i) ^ (2 * n + 1))) * (C₀ * ∏ i, r' ^ μ.1 i) *
          (C₀ * ∏ i, r' ^ ν.1 i) * ((2 * n + 1).factorial : ℝ) ^ 2 := by gcongr
      _ = _ := by
          simp only [hK, mul_zpow, Finset.prod_mul_distrib, ← Finset.prod_pow, zpow_pow_comm]
          ring
  have hbd_s : Summable bd := by
    have s1 := summable_dom n (mul_nonneg (one_pos.trans hρ1).le p'.le) hq1
    have s2 := summable_dom n (mul_nonneg (by positivity) p'.le) hρN
    have := (s1.mul_left K).mul_of_nonneg s2 (fun μ => by positivity) (fun ν => by positivity)
    exact this
  have hlim : ∀ θ, HasSum (fun p => F p θ) ((∏ i, ∏ j, (1 - y i * y' j)) /
      ((∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * y i)) * ∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * y' i)) * w θ) := by
    intro θ
    have := UnitaryLift.stKoike n (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) y y' (snocInvProd_torusExp_ne_zero θ) fun a i => by
      rw [norm_mul, norm_mul, norm_inv, norm_snocInvProd_torusExp θ a]; simp [hy i, hy' i]
    exact this.mul_right (w θ)
  have hmeas : ∀ p, AEStronglyMeasurable (F p) (nu (2 * n)) := by
    rintro ⟨μ, ν⟩
    have hs : Continuous fun θ : Fin (2 * n) → ℝ => SymplecticTransfer.schur (UnitaryLift.mix μ.1 ν.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) :=
      continuous_iff_continuousAt.2 fun θ => (WhittakerFunctionals.schur_cont _ (snocInvProd_torusExp_ne_zero θ)).comp
        (f := fun θ : Fin (2 * n) → ℝ => ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) (continuous_snocInvProd_torusExp n).continuousAt
    exact (((hs.mul continuous_const).mul continuous_const).mul hwc).aestronglyMeasurable
  have hsum := hasSum_integral_of_dominated_convergence (μ := nu (2 * n)) (fun p _ => bd p) hmeas
    (fun p => Eventually.of_forall (hFb p)) (Eventually.of_forall fun _ => hbd_s)
    (integrable_const _) (Eventually.of_forall hlim)
  have hval : ∀ p, ∫ θ, F p θ ∂nu (2 * n) = if p = (zD n, zD n) then (((2 * n + 1).factorial : ℕ) : ℂ) else 0 := by
    rintro ⟨μ, ν⟩
    have e : ∀ θ, F (μ, ν) θ = (SymplecticTransfer.schur μ.1 y * SymplecticTransfer.schur ν.1 y') *
        (SymplecticTransfer.schur (UnitaryLift.mix μ.1 ν.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * w θ) := fun θ => by simp only [hF]; ring
    simp only [e, integral_const_mul, hw, orthSU_char, dominantWeight_eq_zero_iff, Prod.mk.injEq]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hz : ∀ v : Fin n → ℂ, SymplecticTransfer.schur (0 : Fin n → ℤ) v = 1 := fun v => WhittakerFunctionals.schur_zero v
      simp [zD, hz]
    · simp
  simp only [hval] at hsum
  exact hsum.unique (hasSum_ite_eq _ _)

end ArtinGaloisProofs.MatchedMeanOne
