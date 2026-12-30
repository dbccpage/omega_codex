import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.SecondEquationIdentities
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SecondCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.FirstCutoffEquation

variable {B : Base} (W : TowerWithFamilies B)

theorem act_const (i : W.Fam) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (η : ℝ → ℂ) (Λ : ℝ)
    (hη : ∀ ν, Λ < ν → η ν = 0) (a : ℂ) (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (u : ℂ) (z : W.Pt i) :
    act W i (fun ν => a * η ν) Φ u z = a * act W i η Φ u z := by
  obtain ⟨-, hfin, -, -, -, -⟩ := hM _ hB
  set S := (hfin (Real.exp Λ)).2.toFinset with hSdef
  have hS' : ∀ μ, (len μ : ℝ) ≤ Real.exp Λ → μ ∈ S := fun μ h => by simp [hSdef, h]
  rw [act_eq_sum W i hM hB _ Λ (fun ν hν => by simp [hη ν hν]) S hS',
    act_eq_sum W i hM hB _ Λ hη S hS', Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem act_sub (i : W.Fam) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (η η' : ℝ → ℂ) (Λ : ℝ)
    (hη : ∀ ν, Λ < ν → η ν = 0 ∧ η' ν = 0) (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (u : ℂ) (z : W.Pt i) :
    act W i (fun ν => η ν - η' ν) Φ u z = act W i η Φ u z - act W i η' Φ u z := by
  obtain ⟨-, hfin, -, -, -, -⟩ := hM _ hB
  set S := (hfin (Real.exp Λ)).2.toFinset with hSdef
  have hS' : ∀ μ, (len μ : ℝ) ≤ Real.exp Λ → μ ∈ S := fun μ h => by simp [hSdef, h]
  rw [act_eq_sum W i hM hB _ Λ (fun ν hν => by simp [(hη ν hν).1, (hη ν hν).2]) S hS',
    act_eq_sum W i hM hB _ Λ (fun ν hν => (hη ν hν).1) S hS',
    act_eq_sum W i hM hB _ Λ (fun ν hν => (hη ν hν).2) S hS', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem main_id (c : Consts) (i : W.Fam) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hB : B.toPlaces.HasBoundedNormMultiplicity) (e₂ : ℝ)
    (hL : 2 ≤ lX W i) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 3 * aa B + 4) (z : W.Pt i) (s : Finset ℝ) (f : ℝ → ℂ)
    (hF : ∀ v : ℂ, v.re = σ W → act W i (ηP W i (x + 1)) (V0i W c i e₂) v z = ∑ ν ∈ s, f ν * exp (-(ν * v)))
    (u : ℂ) (hu : u.re = σ W) :
    CutoffExpSeriesValue W c i e₂ x u z - op (ηP W i x) (fun v => act W i (ηP W i (x + 1)) (V0i W c i e₂) v z *
                          op (ηP W i (aa B - 1)) (fun v' => act W i (ηP W i (aa B)) (V0 W c i e₂) v' z *
                            CutoffExpSeriesValue W c i e₂ (aa B) v' z) v) u =
      ∑ ν ∈ s, f ν * exp (-(ν * u)) * act W i (win W i x (x + aa B) (aa B - 1) ν)
        (powerSeriesExp (lin fun p (z : W.Pt i) => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ))) u z := by
  have ha : (2 : ℝ) ≤ aa B := by simp [aa]
  set L := lX W i with hLdef
  set q : ℝ := aa B - 1 with hq
  set Λ : ℝ := (4 * aa B + 6) * L with hΛ
  have hP : ∀ y : ℝ, y ≤ 4 * aa B + 5 → ∀ ν, Λ < ν → ηP W i y ν = 0 := fun y hy ν hν =>
    ηP_hi W i y ν (by rw [← hLdef]; nlinarith)
  set Ls := powerSeriesExp (lin fun p (z : W.Pt i) => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ)) with hLs
  have inner : ∀ v : ℂ, v.re = σ W → op (ηP W i q) (fun v' => act W i (ηP W i (aa B)) (V0 W c i e₂) v' z *
      CutoffExpSeriesValue W c i e₂ (aa B) v' z) v = act W i (ηP W i q) Ls v z := by
    intro v hv
    simp only [CutoffExpSeriesValue]
    rw [op_act_act W i hM hB (ηP W i q) (ηP W i (aa B)) (ηP W i (aa B)) (ηP_smooth W i _) (ηP_cpt W i _) Λ
      (fun ν hν => ⟨hP q (by linarith) ν hν, hP _ (by linarith) ν hν, hP _ (by linarith) ν hν⟩) ?_ _ _ z _ v hv,
      V0_mul_Ws_eq_mexp_lin W i hX c e₂]
    intro l l' hl hl'
    by_cases h : l + l' < q * L + 1
    · rw [ηP_one W i _ l hl (by rw [← hLdef]; nlinarith), ηP_one W i _ l' hl' (by rw [← hLdef]; nlinarith)]
      ring
    · rw [ηP_hi W i _ (l + l') (by rw [← hLdef]; linarith)]
      simp
  have e1 : CutoffExpSeriesValue W c i e₂ x u z = op (ηP W i x)
      (fun v => act W i (ηP W i (x + 1)) (V0i W c i e₂) v z * act W i (ηP W i (x + aa B)) Ls v z) u := by
    rw [op_act_act W i hM hB (ηP W i x) (ηP W i (x + 1)) (ηP W i (x + aa B)) (ηP_smooth W i _) (ηP_cpt W i _) Λ
      (fun ν hν => ⟨hP x (by linarith) ν hν, hP (x + 1) (by linarith) ν hν, hP (x + aa B) (by linarith) ν hν⟩) ?_ _ _ z _ u hu,
      CutoffExpSeriesValue, inv_mul_series_eq W i hX c e₂]
    intro l l' hl hl'
    by_cases h : l + l' < x * L + 1
    · rw [ηP_one W i _ l hl (by rw [← hLdef]; nlinarith), ηP_one W i _ l' hl' (by rw [← hLdef]; nlinarith)]
      ring
    · rw [ηP_hi W i _ (l + l') (by rw [← hLdef]; linarith)]
      simp
  rw [e1, op_sum_act W i hM hB _ (ηP W i (x + aa B)) (ηP_smooth W i x) (ηP_cpt W i x) Λ (hP _ (by linarith)) s f Ls z
      (σ W) _ (fun v hv => by rw [hF v hv]) u hu,
    op_sum_act W i hM hB _ (ηP W i q) (ηP_smooth W i x) (ηP_cpt W i x) Λ (hP _ (by linarith)) s f Ls z
      (σ W) _ (fun v hv => by rw [hF v hv, inner v hv]) u hu, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← mul_sub, ← act_sub W i hM hB _ _ Λ
    (fun w hw => ⟨by simp [hP _ (show x + aa B ≤ _ by linarith) w hw], by simp [hP _ (show q ≤ _ by linarith) w hw]⟩)]
  congr 2
  funext w
  simp only [win]
  ring

end ArtinGaloisProofs.SecondCutoffEquation

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem goodMemberCutoffReduction_holds : ArtinGalois.MeanValueTheory.GoodMemberCutoffReduction := by
  unfold ArtinGalois.MeanValueTheory.GoodMemberCutoffReduction
  intro hyp309 _ hyp118 hTail
  have hM : ArtinGalois.MeanValueSeriesProperties.Mono := hyp309.1.1
  have hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties := hyp309.1.2.1
  intro B c Y p hA hY hCl
  obtain ⟨f₂, h2⟩ := hyp118 B c Y p hA hY hCl
  refine ⟨f₂, fun e₂ he₂ => ?_⟩
  obtain ⟨f₃, h3⟩ := h2 e₂ he₂
  refine ⟨f₃, fun e₃ he₃ => ?_⟩
  obtain ⟨f₄, h4⟩ := h3 e₃ he₃
  refine ⟨f₄, fun e₄ he₄ => ?_⟩
  obtain ⟨r, N₀, h5⟩ := h4 e₄ he₄
  refine ⟨r, N₀, fun W hN hAx => ?_⟩
  obtain ⟨C', KQ, TQ, hKQ, hQ⟩ := h5 W hN hAx
  intro M
  set M' : ℕ := M + ⌈C'⌉₊ + A₁ B with hM'
  obtain ⟨rT, KT, TT, hKT, hT⟩ := hTail B c W hAx M'
  obtain ⟨Cd, hCd0, hCd⟩ := ArtinGaloisProofs.SecondCutoffEquation.exists_bound_iteratedDeriv_win W rT
  refine ⟨KQ * Cd * KT, max (max TQ TT) (Real.exp 4), by positivity, fun i hTi => ?_⟩
  intro x hx τ hτ u hu hui
  have hTQ : TQ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTi
  have hTT : TT ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTi
  have hT4 : Real.exp 4 ≤ W.T i := le_trans (le_max_right _ _) hTi
  obtain ⟨s, f, hs, hf, hF⟩ := (hQ i hTQ (W.ev i τ)).1 (x + 1) (by omega) (V0i W c i e₂) (by simp)
  simp only [Nat.cast_add, Nat.cast_one] at hF
  clear hQ
  have hT2 : 2 ≤ W.T i := hAx.T1 i
  have hlogT : 4 ≤ Real.log (W.T i) := (Real.le_log_iff_exp_le (by linarith)).2 hT4
  have hN1 : (1 : ℝ) ≤ W.N := by simp only [TowerWithFamilies.N]; push_cast; linarith [(Nat.cast_nonneg W.n : (0:ℝ) ≤ W.n)]
  have hlX : lX W i = W.N * Real.log (W.T i) := by simp only [lX, TowerWithFamilies.X, Real.log_pow]
  have hL4 : 4 ≤ lX W i := by rw [hlX]; nlinarith
  have hXpos : 0 < W.X i := pow_pos (by linarith) _
  have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith)
  have hx' : (x : ℝ) ≤ 3 * aa B + 4 := by exact_mod_cast hx
  rw [ArtinGaloisProofs.SecondCutoffEquation.main_id W c i hM hX hAx.pl e₂ (by linarith) x (Nat.cast_nonneg _) hx' (W.ev i τ) s f hF u hu]
  set L := lX W i with hLdef
  have ha2 : (2 : ℝ) ≤ aa B := by simp [aa]
  have hσ0 : 0 ≤ σ W := by
    simp only [σ, δ₁]; positivity
  have hσ1 : σ W ≤ 1 := by
    simp only [σ, δ₁, A₁]
    rw [div_le_one (by linarith)]
    have : (1 : ℝ) / (10 * ((5 * aa B + 5 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; nlinarith
    linarith
  set TwistedPartialEulerProduct := powerSeriesExp (lin fun p (z : W.Pt i) => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ)) with hTwistedPartialEulerProduct
  have hq0 : 0 ≤ ((aa B : ℝ) - 1) * L := mul_nonneg (by linarith) (by linarith)
  have hxa : ((aa B : ℝ) - 1) * L ≤ ((x : ℝ) + aa B) * L := by
    have := (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
    nlinarith
  have hact : ∀ ρ : ℝ, ‖act W i (ArtinGaloisProofs.SecondCutoffEquation.win W i x (x + aa B) (aa B - 1) ρ) TwistedPartialEulerProduct u (W.ev i τ)‖ ≤
      Cd * (KT * W.X i ^ (-(M' : ℝ))) := by
    intro ρ
    set η₁ := ArtinGaloisProofs.SecondCutoffEquation.win W i x (x + aa B) (aa B - 1) ρ with hη₁
    set η' : ℝ → ℂ := fun ν => ((Cd : ℝ) : ℂ)⁻¹ * η₁ ν with hη'
    have h1 : ContDiff ℝ rT η' :=
      (contDiff_const.mul (ArtinGaloisProofs.SecondCutoffEquation.contDiff_win W i _ _ _ _)).of_le (by exact_mod_cast le_top)
    have hup : ∀ ν, η₁ ν ≠ 0 → ((aa B : ℝ) - 1) * L ≤ ν ∧ ν ≤ A₁ B * L := by
      intro ν hν
      obtain ⟨e1, e2⟩ := ArtinGaloisProofs.SecondCutoffEquation.mem_interval_of_win_ne_zero W i _ _ _ _ hq0 hxa ν hν
      refine ⟨e1, le_trans e2 ?_⟩
      simp only [A₁]
      push_cast
      rw [← hLdef]
      nlinarith
    have h2 : tsupport η' ⊆ Set.Icc ((aa B - 1) * lX W i) (A₁ B * lX W i) := by
      refine closure_minimal (fun ν hν => ?_) isClosed_Icc
      simp only [Function.mem_support, hη'] at hν
      exact hup ν fun h => hν (by rw [h, mul_zero])
    have h3 : ∀ k ≤ rT, ∀ ν, ‖iteratedDeriv k η' ν‖ ≤ 1 := by
      intro k hk ν
      rw [hη', iteratedDeriv_const_mul_field, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
        abs_of_pos hCd0]
      have := hCd i x (x + aa B) (aa B - 1) ρ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (le_trans hq0 hxa) hq0 k hk ν
      rw [inv_mul_le_iff₀ hCd0]; linarith
    have hb := hT i hTT η' h1 h2 h3 τ hτ u hu hui
    have hΛ : ∀ ν, (A₁ B : ℝ) * L < ν → η₁ ν = 0 := fun ν hν => by
      by_contra h; linarith [(hup ν h).2]
    rw [← hTwistedPartialEulerProduct] at hb
    rw [hη', ArtinGaloisProofs.SecondCutoffEquation.act_const W i hM hAx.pl η₁ _ hΛ, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_pos hCd0, inv_mul_le_iff₀ hCd0] at hb
    exact hb
  have hexp : ∀ ρ ∈ s, ‖exp (-(ρ * u))‖ ≤ W.X i ^ (A₁ B : ℝ) := by
    intro ρ hρ
    rw [norm_exp, Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    have hre : (-(↑ρ * u)).re = -(ρ * σ W) := by simp [Complex.mul_re, hu]
    have h1 : |ρ * σ W| ≤ A₁ B * L * 1 := by
      rw [abs_mul, abs_of_nonneg hσ0]
      exact mul_le_mul (hs ρ hρ) hσ1 hσ0 (le_trans (abs_nonneg _) (hs ρ hρ))
    have hLX : Real.log (W.X i) = L := rfl
    rw [hre, hLX]
    linarith [neg_abs_le (ρ * σ W)]
  have hZ0 : 0 ≤ W.X i ^ (A₁ B : ℝ) * (Cd * (KT * W.X i ^ (-(M' : ℝ)))) := by
    have := hXpos.le
    positivity
  calc _ ≤ ∑ ρ ∈ s, ‖f ρ * exp (-(ρ * u)) * act W i (ArtinGaloisProofs.SecondCutoffEquation.win W i x (x + aa B) (aa B - 1) ρ) TwistedPartialEulerProduct u (W.ev i τ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ρ ∈ s, ‖f ρ‖ * (W.X i ^ (A₁ B : ℝ) * (Cd * (KT * W.X i ^ (-(M' : ℝ))))) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hexp ρ hρ) (hact ρ) (norm_nonneg _)
          (by have := hXpos.le; positivity)) (norm_nonneg _)
    _ = (∑ ρ ∈ s, ‖f ρ‖) * (W.X i ^ (A₁ B : ℝ) * (Cd * (KT * W.X i ^ (-(M' : ℝ))))) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (KQ * W.X i ^ C') * (W.X i ^ (A₁ B : ℝ) * (Cd * (KT * W.X i ^ (-(M' : ℝ))))) :=
        mul_le_mul_of_nonneg_right hf hZ0
    _ = KQ * Cd * KT * (W.X i ^ (C' + (A₁ B : ℝ) + (-(M' : ℝ)))) := by
        rw [Real.rpow_add hXpos (C' + _), Real.rpow_add hXpos C']; ring
    _ ≤ KQ * Cd * KT * W.X i ^ (-(M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 ?_) (by positivity)
        have hc := Nat.le_ceil C'
        simp only [hM']
        push_cast
        linarith

end ArtinGalois.MeanValueTheory
