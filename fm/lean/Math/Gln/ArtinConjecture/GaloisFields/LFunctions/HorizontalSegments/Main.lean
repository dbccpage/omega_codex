import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.IntegralBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.ExponentialDecay
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.ContourResidueClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGaloisProofs.HorizontalEndsEstimate

set_option maxHeartbeats 800000 in
theorem horizontalEndsBound_holds : HorizontalEndsBound := by
  intro B c W hyp n
  obtain ⟨hk, ax, tools, -, hce⟩ := hyp
  have hsymm : A6.Symm := tools.2.2.2.2.1
  have hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties := tools.1.2.2.2.2.2.1
  have C1 := ax.A1.2.1
  have C2 := ax.A1.2.2.1
  set C₀ : ℝ := 4 * c.C₁ * c.C + c.C₁ * c.C + c.C₁ + 1 with hC₀
  have C00 : 0 ≤ C₀ := by positivity
  obtain ⟨Kc, Tc, Kc0, hcr⟩ := ArtinGaloisProofs.ContourWeightMass.contour_weight_polynomial_bounds hsymm hnu ax
  obtain ⟨Kg, Tg, Kg0, hg⟩ := ArtinGaloisProofs.ContourWeightMass.exists_sizeConditions_and_bound_rpow hsymm hnu ax (C₀ + 1) (by linarith)
  obtain ⟨Kω, Tω, Kω0, hom⟩ := norm_omega_le_rpow_on_strip ax
  obtain ⟨Tsm, hsm⟩ := ArtinGaloisProofs.LoneResidue.exists_small_of_large_parameter W c
  obtain ⟨Kce, Tce, -, hce'⟩ := hce B c W ax
  set Cω : ℝ := 4 * c.C₁ * c.C + c.C + 3 with hCω
  set A : ℝ := Cω + c.C₁ * ((c.R : ℝ) + 1) + (C₀ + 1) * ((9 * c.R + 16 * (c.R * c.R) + 12 * c.R : ℕ) : ℝ) with hA
  obtain ⟨x₀, x₀1, hx₀⟩ := gauss_small (A + (W.N : ℝ) * n)
  have θ0 := θc_pos c
  refine ⟨Kω * 8 * Kg ^ (9 * c.R + 16 * (c.R * c.R) + 12 * c.R) * 2 ^ c.R * (1 + 9 * c.R * 3 ^ c.R) * 2 *
      (6 + 52 / θc c) ^ c.R, max (max (max Tc Tg) (max Tω Tsm)) (max (max Tce x₀) (Kc / Kg)), by positivity,
    fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨⟨hTc, hTg⟩, hTω, hTsm⟩, ⟨hTce, hx⟩, hKT⟩ := hi
  obtain ⟨sz, g⟩ := hg i hTg
  have hs := hsm i hTsm
  have hcr_i := hcr i hTc
  have hce_i := hce' i hTce
  have T0 := sz.T0
  have T1 := sz.T1
  intro M Φ b m π S mt q hD
  set Q := Kg * W.T i ^ (C₀ + 1) with hQ
  have hb2 : 2 * dl W i ≤ W.ι i := by
    have h := sz.step (show 1 < 4 by norm_num)
    rw [← sz.iota_eq] at h
    simp only [Nat.cast_ofNat] at h
    exact h
  have KcT : Kc ≤ Kg * W.T i := by rwa [div_le_iff₀ Kg0, mul_comm] at hKT
  have key : ∀ r : ℝ, 0 ≤ r → W.T i ^ (-C₀) ≤ Kc * r → 1 ≤ Q * r := by
    intro r r0 h
    have e1 : W.T i ^ C₀ * W.T i ^ (-C₀) = 1 := by
      rw [Real.rpow_neg T0.le, mul_inv_cancel₀ (by positivity)]
    have e2 : Q = Kg * W.T i * W.T i ^ C₀ := by rw [hQ, Real.rpow_add_one T0.ne']; ring
    have hp : 0 ≤ W.T i ^ C₀ := by positivity
    calc (1 : ℝ) = W.T i ^ C₀ * W.T i ^ (-C₀) := e1.symm
      _ ≤ W.T i ^ C₀ * (Kc * r) := mul_le_mul_of_nonneg_left h hp
      _ ≤ W.T i ^ C₀ * (Kg * W.T i * r) := by gcongr
      _ = Q * r := by rw [e2]; ring
  have hM := hD.1
  have hcrM := (hcr_i M hM).1
  have heps : ∀ π π' z, Couple W c i π π' z → 1 ≤ Q * (-z.re) := by
    intro p p' z hc
    have hz0 : 0 ≤ -z.re := by
      have := g.neg _ _ _ hc.2.1 hc.2.2.1 (g.coupleIsZeroInRegion _ _ _ hc); linarith
    by_cases hp' : p' ∈ M
    · have := hcrM (.inr (p, p', z)) ⟨hc, hp'⟩
      simp only [rho] at this
      exact key _ hz0 this
    · have hp : p ∈ M := (hM.1 _ _ _ hc).2 hp'
      have hc' := (hce_i.2 _ _ _ _ _ hc hc).2.2
      have := hcrM (.inr (p', p, conj z)) ⟨hc', hp⟩
      simp only [rho, Complex.conj_re] at this
      exact key _ hz0 this
  have hres : ∀ π, W.Pool c i π → 1 ≤ Q * W.Res π := by
    intro p hp
    have := hcrM (.inl p) hp
    simp only [rho] at this
    exact key _ (norm_nonneg _) this
  have hΩ : ∀ π, W.Pool c i π → ∀ s : ℂ, W.ι i ≤ s.re → s.re ≤ 2 * W.ι i → |s.im| ≤ 3 * W.H c i →
      ‖W.ω i π s‖ ≤ Kω * W.T i ^ Cω := fun p hp s h1 h2 h3 => hom i hTω sz p hp s h1 h2 h3
  have MB := main_bound ax hnu hk hs g hb2 heps hres hΩ hD
  refine ⟨MB.1, MB.2.trans ?_⟩
  have b0 : 0 ≤ b := b_nonneg hD.2.1
  have hgs : W.T i ^ (A + (W.N : ℝ) * n) * Real.exp (-(W.T i ^ 2) / 4) ≤ 1 := hx₀ _ (hx.trans' le_rfl)
  have := final_arith (T := W.T i) (H := W.H c i) (b := b) (Kω := Kω) (Cω := Cω) (Kg := Kg) (δ := C₀ + 1)
    (θ := θc c) (C₁ := c.C₁) (A := A) (R := c.R) (N := W.N) (n := n) T1 C1 rfl b0 Kω0.le Kg0.le θ0 hA hgs
  refine this.trans (le_of_eq ?_)
  rfl

end ArtinGalois.ContourResidueClaims
