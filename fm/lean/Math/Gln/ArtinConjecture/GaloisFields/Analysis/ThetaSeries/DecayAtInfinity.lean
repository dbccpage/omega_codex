import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.GaussianMajorant
import Gln.ArtinConjecture.GaloisFields.Parts.Part13
set_option autoImplicit false
open Matrix Complex ArtinSoluble.Z.K Filter Topology Metric
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaWeightBound
open ArtinGalois.Z
variable {J : Type} [Fintype J] [DecidableEq J]

lemma main_bound {α : Frac J} {w : (J → ℂ) → ℝ} (hw : IsMajorantWeight α w) {C : Set (J → J → ℂ)} (hC : C ⊆ Dom J)
    (hc : IsCompact C) : ∃ (K c : ℝ) (d : ℕ), 0 ≤ K ∧ 0 < c ∧ ∀ H ∈ C, ∀ r : ℝ, 1 ≤ r → ∀ l,
      ‖α l (Matrix.of (r • H) *ᵥ star l) * cexp (-herm (Matrix.of (r • H)) l l)‖ ≤
        K * r ^ d * (1 + ‖l‖) ^ d * Real.exp (-(r * c) * ‖l‖ ^ 2) * w l := by
  obtain ⟨K, d, hK, hb⟩ := hw.bound
  obtain ⟨c, hc0, hcb⟩ := exists_pos hC hc
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  set D : ℝ := Fintype.card J * max R 0
  have hD : 0 ≤ D := by positivity
  refine ⟨K * (D + 2) ^ d, c, d, by positivity, hc0, fun H hH r hr l => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have ht := norm_nonneg l
  have hu : ‖Matrix.of (r • H) *ᵥ star l‖ ≤ r * D * ‖l‖ := by
    refine (norm_of_mulVec_le _ _).trans ?_
    rw [norm_star, norm_smul, Real.norm_of_nonneg hr0]
    calc (Fintype.card J : ℝ) * (r * ‖H‖) * ‖l‖ ≤ (Fintype.card J : ℝ) * (r * max R 0) * ‖l‖ := by
          gcongr; exact (hR H hH).trans (le_max_left _ _)
      _ = r * D * ‖l‖ := by simp only [D]; ring
  have h1 : 1 + ‖Matrix.of (r • H) *ᵥ star l‖ + ‖l‖ ≤ (D + 2) * r * (1 + ‖l‖) := by
    nlinarith [mul_nonneg hr0 hD, mul_nonneg hr0 ht, mul_le_mul_of_nonneg_right hr ht]
  have h2 : ‖cexp (-herm (Matrix.of (r • H)) l l)‖ ≤ Real.exp (-(r * c) * ‖l‖ ^ 2) := by
    rw [Complex.norm_exp, herm_smul_left, Complex.neg_re, Complex.re_ofReal_mul, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (hcb H hH l) hr0]
  rw [norm_mul]
  calc _ ≤ K * (1 + ‖Matrix.of (r • H) *ᵥ star l‖ + ‖l‖) ^ d * w l * Real.exp (-(r * c) * ‖l‖ ^ 2) :=
        mul_le_mul (hb l _) h2 (norm_nonneg _) (mul_nonneg (by positivity) (hw.nonneg l))
    _ ≤ K * ((D + 2) * r * (1 + ‖l‖)) ^ d * w l * Real.exp (-(r * c) * ‖l‖ ^ 2) := by
        gcongr; exact hw.nonneg l
    _ = _ := by rw [mul_pow, mul_pow]; ring

lemma main_one {α : Frac J} {w : (J → ℂ) → ℝ} (hw : IsMajorantWeight α w) {C : Set (J → J → ℂ)} (hC : C ⊆ Dom J)
    (hc : IsCompact C) : ∃ b : (J → ℂ) → ℝ, Summable b ∧ ∀ H ∈ C, ∀ l,
      ‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ * (1 + ‖l‖) ^ Fintype.card J ≤ b l := by
  obtain ⟨K, c, d, hK, hc0, hb⟩ := main_bound hw hC hc
  refine ⟨fun l => K * (gm (d + Fintype.card J) 0 c l * w l), (hw.summableWeighted _ _ c hc0).mul_left K,
    fun H hH l => ?_⟩
  have := hb H hH 1 le_rfl l
  simp only [one_smul, one_pow, mul_one, one_mul] at this
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
  simp only [gm, pow_zero, mul_one, pow_add]
  ring

lemma holo {α : Frac J} {w : (J → ℂ) → ℝ} (hw : IsMajorantWeight α w) :
    DifferentiableOn ℂ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2)
      (Dom J ×ˢ Set.univ) := by
  intro z hz
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_dom z.1 hz.1
  have hC : closedBall z.1 (ε / 2) ⊆ Dom J := (closedBall_subset_ball (by linarith)).trans hsub
  obtain ⟨b, hb, hbb⟩ := main_one hw hC (isCompact_closedBall _ _)
  set N := Fintype.card J
  set L : ℝ := (N.factorial : ℝ) * (N * (‖z.2‖ + ε)) ^ N
  refine (differentiableAt_tsum (x := z) (R := ε / 4) (by linarith) (hb.mul_left L)
    (fun l => (((hw.diff l).comp (diff_mulVec l)).mul (diff_herm l)).mul (diff_det l))
    fun l y hy => ?_).differentiableWithinAt
  rw [mem_closedBall, Prod.dist_eq] at hy
  have hy1 : y.1 ∈ closedBall z.1 (ε / 2) := mem_closedBall.2 (by linarith [(max_le_iff.1 hy).1])
  have hy2 : ‖y.2‖ ≤ ‖z.2‖ + ε := by
    have := (max_le_iff.1 hy).2
    rw [dist_eq_norm] at this
    linarith [norm_le_insert' y.2 z.2]
  show ‖α l (Matrix.of y.1 *ᵥ star l) * cexp (-herm (Matrix.of y.1) l l) *
      (Matrix.of fun i => Matrix.of (y.2 i) *ᵥ star l).det‖ ≤ L * b l
  rw [norm_mul]
  calc _ ≤ ‖α l (Matrix.of y.1 *ᵥ star l) * cexp (-herm (Matrix.of y.1) l l)‖ *
        (L * (1 + ‖l‖) ^ N) := by
        refine mul_le_mul_of_nonneg_left ((norm_det_le _ _).trans ?_) (norm_nonneg _)
        simp only [L, mul_assoc, ← mul_pow]
        gcongr
        linarith [norm_nonneg l]
    _ ≤ L * b l := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hbb _ hy1 l) (by positivity)

lemma decay [Nonempty J] {α : Frac J} {w : (J → ℂ) → ℝ} (hw : IsMajorantWeight α w) {C : Set (J → J → ℂ)}
    (hC : C ⊆ Dom J) (hc : IsCompact C) (M : ℕ) :
    ∃ c : ℝ, ∀ H ∈ C, ∀ A, ‖A‖ ≤ 1 → ∀ r : ℝ, 1 ≤ r → ‖theta α (r • H) A‖ ≤ c / r ^ M := by
  obtain ⟨K, c, d, hK, hc0, hb⟩ := main_bound hw hC hc
  set N := Fintype.card J
  set m := d + M
  set G : ℝ := K * ((N.factorial : ℝ) * (N : ℝ) ^ N) * ((m.factorial : ℝ) * (2 / c) ^ m)
  have hs := hw.summableWeighted (d + N) (2 * m) (c / 2) (by linarith)
  refine ⟨G * ∑' l, gm (d + N) (2 * m) (c / 2) l * w l, fun H hH A hA r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  refine tsum_of_norm_bounded (g := fun l => G / r ^ M * (gm (d + N) (2 * m) (c / 2) l * w l))
    (by simpa [mul_div_right_comm] using hs.hasSum.mul_left (G / r ^ M)) fun l => ?_
  have hw0 := hw.nonneg l
  rw [norm_mul]
  rcases eq_or_ne l 0 with rfl | hl
  · have hN : 0 < N := Fintype.card_pos
    have := norm_det_le A (0 : J → ℂ)
    rw [norm_zero, mul_zero, zero_pow hN.ne', mul_zero] at this
    rw [le_antisymm this (norm_nonneg _), mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (gm_nonneg _ _ _ _) hw0)
  set t := ‖l‖
  have ht : 0 < t := norm_pos_iff.2 hl
  have hd : ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det‖ ≤
      (N.factorial : ℝ) * (N : ℝ) ^ N * (1 + t) ^ N := by
    refine (norm_det_le _ _).trans ?_
    rw [mul_assoc (N.factorial : ℝ), ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    calc (N : ℝ) * ‖A‖ * t ≤ (N : ℝ) * 1 * t := by gcongr
      _ ≤ N * (1 + t) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have he : r ^ d * Real.exp (-(r * c) * t ^ 2) ≤
      (m.factorial : ℝ) * (2 / c) ^ m * t⁻¹ ^ (2 * m) * Real.exp (-(c / 2) * t ^ 2) / r ^ M := by
    have h1 := Real.pow_div_factorial_le_exp (r * (c / 2 * t ^ 2)) (by positivity) m
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
    calc r ^ m * Real.exp (-(r * c) * t ^ 2)
        ≤ r ^ m * (Real.exp (-(r * (c / 2 * t ^ 2))) * Real.exp (-(c / 2) * t ^ 2)) := by
          rw [← Real.exp_add]
          gcongr
          nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ c * t ^ 2 by positivity)]
      _ ≤ (m.factorial : ℝ) / (c / 2 * t ^ 2) ^ m * Real.exp (-(c / 2) * t ^ 2) := by
          rw [← mul_assoc]
          gcongr
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          linarith
      _ = (m.factorial : ℝ) * (2 / c) ^ m * t⁻¹ ^ (2 * m) * Real.exp (-(c / 2) * t ^ 2) := by
          rw [mul_pow, pow_mul, inv_pow, inv_pow, show (2 / c) ^ m = ((c / 2) ^ m)⁻¹ by rw [← inv_pow, inv_div]]
          field_simp
  calc _ ≤ K * r ^ d * (1 + t) ^ d * Real.exp (-(r * c) * t ^ 2) * w l *
        ((N.factorial : ℝ) * (N : ℝ) ^ N * (1 + t) ^ N) :=
        mul_le_mul (hb H hH r hr l) hd (norm_nonneg _) (by positivity)
    _ = K * ((N.factorial : ℝ) * (N : ℝ) ^ N) * (1 + t) ^ (d + N) * w l *
        (r ^ d * Real.exp (-(r * c) * t ^ 2)) := by rw [pow_add]; ring
    _ ≤ K * ((N.factorial : ℝ) * (N : ℝ) ^ N) * (1 + t) ^ (d + N) * w l *
        ((m.factorial : ℝ) * (2 / c) ^ m * t⁻¹ ^ (2 * m) * Real.exp (-(c / 2) * t ^ 2) / r ^ M) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by simp only [G, gm]; ring

end ArtinGaloisProofs.ThetaWeightBound

theorem ArtinGalois.Z.theta_decay_at_infinity_holds : ArtinGalois.Z.T1a := by
  intro J _ _ _ α hα
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.ThetaWeightBound.exists_wt hα
  exact ⟨ArtinGaloisProofs.ThetaWeightBound.holo hw, fun C hC hc =>
    ⟨ArtinGaloisProofs.ThetaWeightBound.main_one hw hC hc, fun M => ArtinGaloisProofs.ThetaWeightBound.decay hw hC hc M⟩⟩
