import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.RankZero
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormSquareSeriesBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem real_phi {S Kd Cd r y lT : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2) (hylog : Real.log y = -10 * Real.log lT)
    (hC : 0 ≤ Cd) (hr : 0 ≤ r) (hS : S ≤ Real.log Kd + Cd * Real.log (1 + 2 * y) - r * Real.log (2 * y)) :
    S ≤ Real.log Kd + Cd * Real.log 3 + 10 * r * Real.log lT := by
  have h1 : Real.log (1 + 2 * y) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log y ≤ Real.log (2 * y) := Real.log_le_log hy (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 hC
  have h4 := mul_le_mul_of_nonneg_left h2 hr
  rw [hylog] at h4
  linarith

theorem real_forms {N K2 ε E lT y c δ Tp : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2) (hylog : Real.log y = -10 * Real.log lT)
    (hlT : 0 < lT) (hε : 0 < ε) (hεE : ε * (2 * E) ≤ δ / 2) (hc0 : 0 ≤ c) (hcT : c ≤ Tp) (hTp : 0 < Tp)
    (hlogTp : Real.log Tp = E * lT)
    (hF : 2 * y / (2 * y + 1) * Real.exp N ≤ K2 * (c * c * (1 + 2 * y)) ^ ε) :
    N ≤ Real.log K2 + ε * Real.log 3 + δ / 2 * lT + 10 * Real.log lT := by
  have hX0 : 0 ≤ c * c * (1 + 2 * y) := by positivity
  have hXle : c * c * (1 + 2 * y) ≤ Tp * Tp * 3 :=
    mul_le_mul (mul_le_mul hcT hcT hc0 hTp.le) (by linarith) (by positivity) (by positivity)
  have hX : (c * c * (1 + 2 * y)) ^ ε ≤ (Tp * Tp * 3) ^ ε := Real.rpow_le_rpow hX0 hXle hε.le
  have hq : 0 < 2 * y / (2 * y + 1) := by positivity
  have hL : 0 < 2 * y / (2 * y + 1) * Real.exp N := by positivity
  have hK2 : 0 < K2 := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hX0 ε)
    linarith
  have key : 2 * y / (2 * y + 1) * Real.exp N ≤ K2 * (Tp * Tp * 3) ^ ε :=
    hF.trans (mul_le_mul_of_nonneg_left hX hK2.le)
  have hT3 : 0 < Tp * Tp * 3 := by positivity
  have hl := Real.log_le_log hL key
  rw [Real.log_mul hq.ne' (Real.exp_pos N).ne', Real.log_exp,
    Real.log_mul hK2.ne' (Real.rpow_pos_of_pos hT3 ε).ne', Real.log_rpow hT3,
    Real.log_mul (by positivity) (by norm_num), Real.log_mul hTp.ne' hTp.ne', hlogTp] at hl
  have hq2 : Real.log y ≤ Real.log (2 * y / (2 * y + 1)) := by
    refine Real.log_le_log hy ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h5 : ε * (2 * E) * lT ≤ δ / 2 * lT := mul_le_mul_of_nonneg_right hεE hlT.le
  rw [hylog] at hq2
  nlinarith

variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem DD_self_eq_div_mul_D (hL : ArtinGalois.AsaiFamilyMasses.L1D) (hb : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw) (R : ℕ) (π : (base T).Form) (h1 : 1 ≤ (base T).rank π)
    (hR : (base T).rank π ≤ R) :
    AnalyticOnNhd ℂ ((worldOfWeightMass T Tw n gc D).DD π π) {z | -2 / (((base T).rank π : ℝ) ^ 2 + 1) < z.re} ∧
    ∀ z : ℂ, 0 < z.re → (worldOfWeightMass T Tw n gc D).DD π π z =
      z / (z + 1) * Places.D (sh ((worldOfWeightMass T Tw n gc D).dat π) z) (st ((worldOfWeightMass T Tw n gc D).dat π)) := by
  obtain ⟨C, hC⟩ := hL k k' L K hS T gc hb R
  obtain ⟨K₁, hK⟩ := hC Tw n 1 le_rfl
  obtain ⟨g, ⟨hgd, hg⟩, -⟩ := hK π π hR hR
  have e : (W0 T Tw n gc).dat π = Places.off (PlacesOfRealSubfield Tw) ((base T).dat π) := rfl
  rw [e] at hg
  have hr1 : (1 : ℝ) ≤ ((base T).rank π : ℝ) := by exact_mod_cast h1
  have hx0 : -1 ≤ -2 / (((base T).rank π : ℝ) ^ 2 + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G
      {z | (-2 / ((max ((base T).rank π) ((base T).rank π) : ℝ) ^ 2 + 1)) < z.re} ∧
      ∀ z : ℂ, 0 < z.re → G z = (if π = π then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π)) z)
          (Places.st (Places.off (PlacesOfRealSubfield Tw) ((base T).dat π))) := by
    refine ⟨fun z => g z / (z + 1), ?_, ?_⟩
    · intro z hz
      simp only [max_self, Set.mem_ofPred_eq] at hz
      have : z + 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      exact (hgd.analyticAt z).div (analyticAt_id.add analyticAt_const) this
    · intro z hz
      simp only [if_true]
      rw [hg z hz]
      simp only [if_true]
      rw [mul_div_right_comm]
      rfl
  have hDD : (worldOfWeightMass T Tw n gc D).DD π π = hex.choose := by
    funext z
    show DDc (base T) (PlacesOfRealSubfield Tw) π π z = _
    unfold DDc
    exact dif_pos hex
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hDD]
    have := hex.choose_spec.1
    simpa only [max_self] using this
  · rw [hDD, hex.choose_spec.2 z hz, if_pos rfl]
    rfl

end ArtinGaloisProofs.NormSquareSeriesBound
