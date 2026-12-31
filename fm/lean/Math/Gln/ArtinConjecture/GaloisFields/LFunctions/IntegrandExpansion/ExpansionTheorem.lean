import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.SumOverSubsets
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
set_option maxHeartbeats 800000 in
theorem expand_main (hch : MeanValueIntermediateSteps.ChoiceEx) (freg : FactorConvergenceClaims.IntegrandFactorsEntire) (fabs : FactorConvergenceClaims.InteractionAbsolutelyConvergent) (fsame : FactorConvergenceClaims.CommonShiftFactors) (fleg : FactorConvergenceClaims.LegSizeBounds)
    (fmeas : FactorConvergenceClaims.IntegrandMeasurableOnContours) : MeanValueTheory.ExpandA := by
  intro hT hmass hkeep h61 c
  obtain ⟨C₁, hmassc⟩ := hmass c
  obtain ⟨C₂, hsame⟩ := fsame hT hch h61 c
  obtain ⟨C₃, hmeas⟩ := fmeas hT hch freg c
  obtain ⟨Kw, hw⟩ := integrable_wA_and_integral_norm_le hT.2.2.1
  refine ⟨0, fun e₁ _ => ⟨0, fun e₂ _ => ⟨max 1 ⌈e₁⌉₊, fun B W hN ax nB => ?_⟩⟩⟩
  obtain ⟨K₁, T₁, -, hm₁⟩ := hmassc B W ax
  obtain ⟨K₂, T₂, -, hm₂⟩ := hsame B W ax
  obtain ⟨K₃, T₃, -, hm₃⟩ := hmeas B W ax
  obtain ⟨n₁, U₁, hn₁⟩ := pw K₁ C₁
  obtain ⟨n₂, U₂, hn₂⟩ := pw K₂ C₂
  obtain ⟨n₃, U₃, hn₃⟩ := pw K₃ C₃
  obtain ⟨n₄, U₄, hn₄⟩ := pw 6 c.C₁
  obtain ⟨n₅, U₅, hn₅⟩ := pw (‖(2 * Real.pi : ℂ)⁻¹‖ * (Kw * Real.exp (4 * e₂))) 1
  obtain ⟨T₀, M₀, hctx⟩ := ctx_of_legs hT fabs fleg c e₁ ax ((Nat.le_ceil e₁).trans
    (by exact_mod_cast (le_max_right _ _).trans hN)) nB
  obtain ⟨Ts, hTs⟩ := ArtinGaloisProofs.LoneResidue.exists_small_of_large_parameter W c
  obtain ⟨q, hq⟩ : ∃ q, q = n₂ + n₃ + n₄ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = c.R * c.R + 3 * c.R := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = n₅ + n₁ + q * p + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = nB + 2 * c.A := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (q * p + 1) + E * (2 * c.A) + 2 * (c.R * c.R + c.R + 1) + 2 * J := ⟨_, rfl⟩
  obtain ⟨Kk, Tk, hKk, hk⟩ := (hkeep B c W ax).2 m
  refine ⟨2 ^ (2 * c.A) * ((1 + 2 * c.A) * Kk * ((c.R : ℝ) + 1) ^ J), max (max (max Kk Tk) (max T₀ Ts))
    (max (max (max U₁ T₁) (max U₂ T₂)) (max (max U₃ T₃) (max (max U₄ U₅) ((c.R : ℝ) + 1)))), by positivity,
    fun i hi M hM a₀ n r med lg hlegs => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨⟨-, hTk⟩, hT0, hTsi⟩, ⟨⟨hU₁, hT₁⟩, hU₂, hT₂⟩, ⟨hU₃, hT₃⟩, ⟨hU₄, hU₅⟩, hR⟩ := hi
  have hs := hTs i hTsi
  have hι := hs.ι0
  have h1 : 1 ≤ W.T i := by linarith [ax.T1 i]
  obtain ⟨hfin, hcard, hon, -⟩ := hm₃ i hT₃ M hM
  have hH0 : 0 ≤ W.H c i := zero_le_one.trans (ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i)
  have hrk : ∀ π, W.Pool c i π → 1 ≤ B.rank π := fun π hπ =>
    (hon (pt W i M (.inl π) 0) ⟨hπ, 0, ⟨by linarith, by linarith⟩, rfl⟩).2.1
  have hQ : (1 : ℝ) ≤ W.T i ^ q := one_le_pow₀ h1
  have le_q : ∀ k ≤ q, W.T i ^ k ≤ W.T i ^ q := fun k hk => pow_le_pow_right₀ h1 hk
  have hcard' := (hcard.trans (hn₃ _ hU₃)).trans (le_q _ (by omega))
  have hH : 6 * W.H c i ≤ W.T i ^ q := (hn₄ _ hU₄).trans (le_q _ (by omega))
  have hy : (0 : ℝ) ≤ c.y := by linarith [hs.ιy]
  have hwt : ∀ ξ, OnC W c i M ξ → ‖wt W c i ξ‖ ≤ W.T i ^ q := fun ξ hξ => by
    have h := ((hm₂ i hT₂ M hM ξ hξ).2.1 0 le_rfl hy
      (fun a ha => ((hon ξ hξ).2.2 a (by simpa using ha)).2)).1
    simp only [Complex.zero_re, mul_zero, Real.rpow_zero, mul_one, add_zero] at h
    exact (h.trans (hn₂ _ hU₂)).trans (le_q _ (by omega))
  have hpf : ∀ ξ ξ₁, OnC W c i M ξ → OnC W c i M ξ₁ → ‖pfG W 0 ξ ξ₁‖ ≤ W.T i ^ q := fun ξ ξ₁ hξ hξ₁ => by
    have h := ((hm₂ i hT₂ M hM ξ hξ).2.2 ξ₁ hξ₁).2 0 le_rfl hy (by simp; positivity)
    simp only [add_zero] at h
    exact (h.trans (hn₂ _ hU₂)).trans (le_q _ (by omega))
  have hO := op_nu ax hs (K := K₁ * W.T i ^ C₁) fun Φ b hΦ => by
    have h := hm₁ i hT₁ (W.ι i) le_rfl (by linarith [hs.ιy]) Φ b 0 fun cf h1 =>
      ⟨hΦ cf h1, fun h => absurd h (Nat.not_lt_zero _)⟩
    simpa using h
  have hO' := op_nu' ax hT.1.2.2.2.2.2.1 hs hQ hfin hcard' hH hpf hwt
  obtain ⟨hwi, hwb⟩ := hw B W i e₂ hs.L2 (by linarith [ax.T1 i])
  have hα : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) ≤ W.T i ^ n₅ := by
    refine (mul_le_mul_of_nonneg_left hwb (norm_nonneg _)).trans ?_
    have := hn₅ _ hU₅
    rw [Real.rpow_one, mul_assoc] at this
    exact this
  have hM' : ((c.R : ℝ) + 1) * (W.T i ^ q) ^ (c.R * c.R + 3 * c.R) ≤ W.T i ^ (q * p + 1) := by
    rw [← hp, ← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  have hT0' : (0 : ℝ) ≤ W.T i := by linarith
  have hint0 : 0 ≤ ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) := by positivity
  have hle : ∀ k, k + n₅ ≤ E → W.T i ^ n₅ * W.T i ^ k ≤ W.T i ^ E := fun k hk => by
    rw [← pow_add]; exact pow_le_pow_right₀ h1 (by omega)
  have hmain := main_diff (J := J) (N := W.T i ^ E) (hctx i hT0 hrk a₀ n r med lg hlegs) hT.1.2.2.2.2.1 ax.pl ax.a3
    hO hO' (by positivity) hwi
    ((mul_le_mul_of_nonneg_left (hn₁ _ hU₁) hint0).trans
      ((mul_le_mul_of_nonneg_right hα (by positivity)).trans (hle _ (by omega))))
    ((mul_le_mul_of_nonneg_left hM' hint0).trans
      ((mul_le_mul_of_nonneg_right hα (by positivity)).trans (hle _ (by omega))))
    (hα.trans (pow_le_pow_right₀ h1 (by omega))) (one_le_pow₀ h1)
    (ε := Kk * W.X i ^ (-(m : ℝ))) (mul_nonneg hKk.le (Real.rpow_nonneg (pow_nonneg hT0' _) _))
    (fun Φ b _ hperm hb hd => hk i hTk M hM Φ b hperm (fun cf h h' => hb cf ⟨h, h'⟩) hd)
    hlegs.1 (by
      have := hlegs.2.1
      have := hlegs.1
      omega)
  refine hmain.trans ?_
  have hX : W.X i ^ (-(m : ℝ)) ≤ (W.T i ^ m)⁻¹ := by
    rw [Real.rpow_neg (by unfold TowerWithFamilies.X; positivity), Real.rpow_natCast]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hT0' ?_ m)
    exact le_self_pow₀ h1 (by have := (le_max_left _ _).trans hN; omega)
  have hA1 : 1 + ((c.R : ℝ) + 1) * (W.T i ^ q) ^ (c.R * c.R + 3 * c.R) * (2 * c.A : ℕ) ≤
      (1 + 2 * c.A) * W.T i ^ (q * p + 1) := by
    push_cast
    rw [one_add_mul]
    exact add_le_add (one_le_pow₀ h1) ((mul_le_mul_of_nonneg_right hM' (by positivity)).trans (le_of_eq (mul_comm _ _)))
  have hb : bH c (W.T i ^ 2) J = ((c.R : ℝ) + 1) ^ J * W.T i ^ (2 * (c.R * c.R + c.R + 1) + 2 * J) := by
    unfold bH; rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
  rw [hb]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul hA1 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX hKk.le) (by positivity)) ?_ (by positivity)).trans (le_of_eq ?_)) (by positivity)
  · exact mul_nonneg (mul_nonneg hKk.le (Real.rpow_nonneg (pow_nonneg hT0' _) _)) (by positivity)
  · have hne : W.T i ^ m ≠ 0 := by positivity
    field_simp
    rw [hm, add_assoc _ (2 * (c.R * c.R + c.R + 1)), pow_add, pow_add, ← pow_mul]
    ring

end ArtinGaloisProofs.GroupExpansionBounds
