import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.MainIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.DerivativeBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem act_const_mul {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (η : ℝ → ℂ) (Λ : ℝ) (hη : ∀ ν, Λ < ν → η ν = 0) (a : ℂ)
    (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (u : ℂ) (z : W.Pt i) :
    act W i (fun ν => a * η ν) Φ u z = a * act W i η Φ u z := by
  obtain ⟨-, hfin, -, -, -, -⟩ := hM _ hB
  set S := (hfin (Real.exp Λ)).2.toFinset with hSdef
  have hS' : ∀ μ, (len μ : ℝ) ≤ Real.exp Λ → μ ∈ S := fun μ h => by simp [hSdef, h]
  rw [act_eq_sum W i hM hB _ Λ (fun ν hν => by simp [hη ν hν]) S hS',
    act_eq_sum W i hM hB _ Λ hη S hS', Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

end ArtinGaloisProofs.FirstCutoffEquation

namespace ArtinGalois.N6b
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem firstEquationOfFactorization_holds : FirstEquationOfFactorization := by
  intro hQR hyp309 _ _ hTail
  have hM : ArtinGalois.MeanValueSeriesProperties.Mono := hyp309.1.1
  have hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties := hyp309.1.2.1
  intro B c Y p hA hY hCl
  obtain ⟨f₂, h2⟩ := hQR B c Y p hA hY hCl
  refine ⟨f₂, fun e₂ he₂ => ?_⟩
  obtain ⟨f₃, h3⟩ := h2 e₂ he₂
  refine ⟨f₃, fun e₃ he₃ => ?_⟩
  obtain ⟨f₄, h4⟩ := h3 e₃ he₃
  refine ⟨f₄, fun e₄ he₄ => ?_⟩
  obtain ⟨r, N₀, h5⟩ := h4 e₄ he₄
  refine ⟨r, N₀, fun W hN hAx => ?_⟩
  obtain ⟨C', KQ, TQ, hKQ, hQ⟩ := h5 W hN hAx
  intro M
  set M' : ℕ := M + ⌈C'⌉₊ + 2 * aa B + 3 with hM'
  obtain ⟨rT, KT, TT, hKT, hT⟩ := hTail B c W hAx M'
  obtain ⟨Cd, hCd1, hCd⟩ := ArtinGaloisProofs.FirstCutoffEquation.ηP_deriv_bdd W rT
  refine ⟨KQ * (2 * Cd) * KT, max (max TQ TT) (Real.exp 4), by positivity, fun i hTi => ?_⟩
  intro vdm ψ η j hAdm τ hτ u hu hui
  have hTQ : TQ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTi
  have hTT : TT ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTi
  have hT4 : Real.exp 4 ≤ W.T i := le_trans (le_max_right _ _) hTi
  obtain ⟨s, R, hs, hR, hQζ⟩ := hQ i hTQ vdm ψ η j hAdm (W.ev i τ)
  clear hQ
  have hT2 : 2 ≤ W.T i := hAx.T1 i
  have hlogT : 4 ≤ Real.log (W.T i) := (Real.le_log_iff_exp_le (by linarith)).2 hT4
  have hN1 : (1 : ℝ) ≤ W.N := by simp only [TowerWithFamilies.N]; push_cast; linarith [(Nat.cast_nonneg W.n : (0:ℝ) ≤ W.n)]
  have hlX : lX W i = W.N * Real.log (W.T i) := by simp only [lX, TowerWithFamilies.X, Real.log_pow]
  have hL4 : 4 ≤ lX W i := by rw [hlX]; nlinarith
  have hXpos : 0 < W.X i := pow_pos (by linarith) _
  have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith)
  rw [ArtinGaloisProofs.FirstCutoffEquation.main_id W c i hM hAx.pl e₂ e₄ vdm ψ η j (W.ev i τ) hL4 s R hs hQζ u hu,
    ArtinGaloisProofs.FirstCutoffEquation.V0_mul_Ws_eq_mexp_lin W i hX c e₂]
  set L := lX W i with hLdef
  have ha0 : (0 : ℝ) ≤ aa B := Nat.cast_nonneg _
  have haL : 0 ≤ (aa B : ℝ) * L := mul_nonneg ha0 (by linarith)
  have hσ0 : 0 ≤ σ W := by
    simp only [σ, δ₁]; positivity
  have hσ1 : σ W ≤ 1 := by
    simp only [σ, δ₁, A₁]
    rw [div_le_one (by linarith)]
    have : (1 : ℝ) / (10 * ((5 * aa B + 5 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; nlinarith
    linarith
  set TwistedPartialEulerProduct := powerSeriesExp (lin fun p (z : W.Pt i) => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ)) with hTwistedPartialEulerProduct
  have hact : ∀ ρ ∈ s, ‖act W i (fun ν => ηP W i (aa B) (ν + ρ)) TwistedPartialEulerProduct u (W.ev i τ)‖ ≤
      2 * Cd * (KT * W.X i ^ (-(M' : ℝ))) := by
    intro ρ hρ
    obtain ⟨hρ1, hρ2⟩ := hs ρ hρ
    set η' : ℝ → ℂ := fun ν => ((2 * Cd : ℝ) : ℂ)⁻¹ * ηP W i (aa B) (ν + ρ) with hη'
    have hsm : ContDiff ℝ ∞ (fun ν => ηP W i (aa B) (ν + ρ)) :=
      (ArtinGaloisProofs.FirstCutoffEquation.ηP_smooth W i _).comp (contDiff_id.add contDiff_const)
    have h1 : ContDiff ℝ rT η' := (contDiff_const.mul hsm).of_le (by exact_mod_cast le_top)
    have h2 : tsupport η' ⊆ Set.Icc ((aa B - 1) * lX W i) (A₁ B * lX W i) := by
      refine closure_minimal (fun ν hν => ?_) isClosed_Icc
      simp only [Function.mem_support, hη'] at hν
      have hne : ηP W i (aa B) (ν + ρ) ≠ 0 := fun h => hν (by rw [h, mul_zero])
      have e1 : -1 < ν + ρ := by
        by_contra h; exact hne (ArtinGaloisProofs.FirstCutoffEquation.ηP_lo W i _ _ (not_lt.mp h))
      have e2 : ν + ρ < aa B * lX W i + 1 := by
        by_contra h; exact hne (ArtinGaloisProofs.FirstCutoffEquation.ηP_hi W i _ _ (not_lt.mp h))
      simp only [A₁]
      push_cast
      constructor <;> nlinarith
    have h3 : ∀ k ≤ rT, ∀ ν, ‖iteratedDeriv k η' ν‖ ≤ 1 := by
      intro k hk ν
      rw [hη', iteratedDeriv_const_mul_field, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      have := hCd i (aa B) haL ρ k hk ν
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have hb := hT i hTT η' h1 h2 h3 τ hτ u hu hui
    have hΛ : ∀ ν, (4 * aa B + 4) * L < ν → ηP W i (aa B) (ν + ρ) = 0 :=
      fun ν hν => ArtinGaloisProofs.FirstCutoffEquation.ηP_hi W i _ _ (by nlinarith)
    have heq := ArtinGaloisProofs.FirstCutoffEquation.act_const_mul W i hM hAx.pl (fun ν => ηP W i (aa B) (ν + ρ)) _ hΛ
      (((2 * Cd : ℝ) : ℂ)⁻¹) TwistedPartialEulerProduct u (W.ev i τ)
    rw [← hTwistedPartialEulerProduct] at hb
    change ‖act W i (fun ν => ((2 * Cd : ℝ) : ℂ)⁻¹ * ηP W i (aa B) (ν + ρ)) TwistedPartialEulerProduct u (W.ev i τ)‖ ≤ _ at hb
    rw [heq, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      inv_mul_le_iff₀ (by linarith)] at hb
    exact hb
  have hexp : ∀ ρ ∈ s, ‖exp (-(ρ * u))‖ ≤ W.X i ^ ((2 * aa B + 5 / 2 : ℝ)) := by
    intro ρ hρ
    obtain ⟨hρ1, hρ2⟩ := hs ρ hρ
    rw [norm_exp, Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    have hre : (-(↑ρ * u)).re = -(ρ * σ W) := by simp [Complex.mul_re, hu]
    have hLX : Real.log (W.X i) = L := rfl
    rw [hre, hLX]
    have hρ0 : ρ ≤ 0 := by nlinarith
    nlinarith [mul_le_mul_of_nonpos_left hσ1 hρ0]
  have hZ0 : 0 ≤ W.X i ^ ((2 * aa B + 5 / 2 : ℝ)) * (2 * Cd * (KT * W.X i ^ (-(M' : ℝ)))) := by
    have := hXpos.le
    positivity
  calc _ ≤ ∑ ρ ∈ s, ‖R ρ * exp (-(ρ * u)) * act W i (fun ν => ηP W i (aa B) (ν + ρ)) TwistedPartialEulerProduct u (W.ev i τ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ρ ∈ s, ‖R ρ‖ * (W.X i ^ ((2 * aa B + 5 / 2 : ℝ)) * (2 * Cd * (KT * W.X i ^ (-(M' : ℝ))))) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hexp ρ hρ) (hact ρ hρ) (norm_nonneg _)
          (by have := hXpos.le; positivity)) (norm_nonneg _)
    _ = (∑ ρ ∈ s, ‖R ρ‖) * (W.X i ^ ((2 * aa B + 5 / 2 : ℝ)) * (2 * Cd * (KT * W.X i ^ (-(M' : ℝ))))) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (KQ * W.X i ^ C') * (W.X i ^ ((2 * aa B + 5 / 2 : ℝ)) * (2 * Cd * (KT * W.X i ^ (-(M' : ℝ))))) :=
        mul_le_mul_of_nonneg_right hR hZ0
    _ = KQ * (2 * Cd) * KT * (W.X i ^ (C' + (2 * aa B + 5 / 2 : ℝ) + (-(M' : ℝ)))) := by
        rw [Real.rpow_add hXpos (C' + _), Real.rpow_add hXpos C']; ring
    _ ≤ KQ * (2 * Cd) * KT * W.X i ^ (-(M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 ?_) (by positivity)
        have hc := Nat.le_ceil C'
        simp only [hM']
        push_cast
        linarith

end ArtinGalois.N6b
