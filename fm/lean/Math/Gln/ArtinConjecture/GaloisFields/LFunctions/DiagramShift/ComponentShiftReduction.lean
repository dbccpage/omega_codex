import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.FactorCount
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

set_option maxHeartbeats 800000 in
theorem componentShift_of_factor_facts (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hKc : ArtinGalois.MeanValueIntermediateSteps.KernelTransformProperties) (hL61a : ArtinGalois.A6.ContourWeightEstimate) (hL63 : ArtinGalois.A6.FactorApproximationEstimate) (hCh : ArtinGalois.MeanValueIntermediateSteps.ChoiceEx)
    (hReg : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire) (hAbs : ArtinGalois.FactorConvergenceClaims.InteractionAbsolutelyConvergent) (hSame : ArtinGalois.FactorConvergenceClaims.CommonShiftFactors) (hLeg : ArtinGalois.FactorConvergenceClaims.LegSizeBounds) (hMeas : ArtinGalois.FactorConvergenceClaims.IntegrandMeasurableOnContours)
    (hSh : ArtinGalois.FactorConvergenceClaims.Shear) : ArtinGalois.MeanValueIntermediateSteps.ContourShiftSinglePiece := by
  intro c
  obtain ⟨C63, e63, h63⟩ := hL63 c
  refine ⟨e63, fun e₁ he₁ => ⟨0, fun e₂ he₂ => ?_⟩⟩
  obtain ⟨N63, hN63⟩ := h63 e₁ he₁
  obtain ⟨Cs, hS⟩ := hSame hT hCh hL61a c
  obtain ⟨Cm, hM⟩ := hMeas hT hCh hReg c
  refine ⟨max N63 ⌈e₁⌉₊, fun B W hN hax nB => ?_⟩
  obtain ⟨⟨K63, T63, auxConst_nonneg, h63i⟩, -⟩ := hN63 B W (le_of_max_le_left hN) hax nB
  obtain ⟨hKFiniteCoefficientDecay, hAbsLs⟩ := hAbs hT B c W hax
  obtain ⟨Ka, Ta, hKa, hAi⟩ := hAbsLs 1 one_pos
  obtain ⟨Ks, Ts, hKs, hSi⟩ := hS B W hax
  obtain ⟨Km, Tm, hKm, hMi⟩ := hM B W hax
  obtain ⟨hLegLs, M₀, hBall⟩ := hLeg hT B c W hax nB
  obtain ⟨Kg, Tg, hKg, hLi⟩ := hLegLs 1 one_pos
  obtain ⟨Kb, hKb⟩ := hax.a3.l32 M₀
  obtain ⟨hMono, -, -, -, -, hNu, hPoint⟩ := hT.1
  have hy : 0 < c.y := by
    have : 0 < c.ϑ := by unfold Consts.ϑ; positivity
    unfold Consts.y; linarith
  have hy20 : c.y ≤ 1 / 20 := by
    unfold Consts.y Consts.ϑ
    have : (1 : ℝ) ≤ (c.R : ℝ) ^ 2 + 1 := by nlinarith
    have : 1 / ((c.R : ℝ) ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  set Nf : ℕ := 2 * c.A + c.R + c.R * c.R + c.R + 2 * c.A + nB + c.R + 1 + 2 * c.R with hNf
  set Jk : ℝ := ∫ θ : ℝ, ‖ArtinGalois.MeanValueIntermediateSteps.kc (((3 * c.y : ℝ) : ℂ) + θ * I)‖ with hJk
  have hJk0 : 0 ≤ Jk := integral_nonneg fun θ => norm_nonneg _
  set Kbig : ℝ := 1 + K63 + Ka + Ks + Km + Kg + max Kb 0 + Jk + 53 with hKbig
  set cb : ℝ := |e₁ * C63| + 1 + |Cs| + |Cm| + 3 * c.y * e₂ + W.N * c.y + c.C₁ with hcb
  obtain ⟨Tg', hTg'⟩ := gauss_small c.C₁ hax.A1.2.1 (Kbig ^ Nf) (cb * Nf)
  refine ⟨1, max (max (max T63 Ta) (max Ts Tm)) (max (max Tg Tg') (max 2 (Real.exp (4 / c.y)))), one_pos,
    fun i hTi => ?_⟩
  have hT2 : 2 ≤ W.T i := hax.T1 i
  have hT1 : 1 ≤ W.T i := by linarith
  have hT0 : 0 < W.T i := by linarith
  have hTi' : ∀ {x : ℝ}, x ≤ max (max (max T63 Ta) (max Ts Tm)) (max (max Tg Tg') (max 2 (Real.exp (4 / c.y)))) →
      x ≤ W.T i := fun h => h.trans hTi
  have hT63 : T63 ≤ W.T i := hTi' (by simp)
  have hTa : Ta ≤ W.T i := hTi' (by simp)
  have hTs : Ts ≤ W.T i := hTi' (by simp)
  have hTm : Tm ≤ W.T i := hTi' (by simp)
  have hTg : Tg ≤ W.T i := hTi' (by simp)
  have hTg2 : Tg' ≤ W.T i := hTi' (by simp)
  have hTe : Real.exp (4 / c.y) ≤ W.T i := hTi' (by simp)
  have hlogpos : 0 < Real.log (W.T i) := Real.log_pos (by linarith)
  have hlog : 4 / c.y ≤ Real.log (W.T i) := (Real.le_log_iff_exp_le hT0).2 hTe
  have hι : 0 < W.ι i := by simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; positivity
  have hιy : 4 * W.ι i ≤ c.y := by
    simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]
    rw [div_le_iff₀ hy] at hlog
    rw [mul_one_div, div_le_iff₀ hlogpos]; linarith
  have hX1 : 1 ≤ W.X i := one_le_pow₀ hT1
  have hA1 : 1 ≤ c.A := hax.A1.1
  intro M hChoice a₀ n r med lg hlegs m hm d a hv hinactive
  have h63' := h63i i hT63
  have hA' := hAi i hTa
  have hS' := hSi i hTs M hChoice
  have hM' := hMi i hTm M hChoice
  have hL' := hLi i hTg
  have hKb' := (hKb i).1
  obtain ⟨o₀, hΓ, hint, -⟩ := hPoint B c W hax i
  have hsrc := hlegs.2.2.1
  have hfinY : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite := fun Y => ((hMono B.toPlaces hax.pl).2.1 Y).1
  have env : Env W c i M e₁ nB a₀ med lg m (K63 * (W.T i ^ e₁) ^ C63) (Ka * W.T i ^ (1 : ℝ)) (Ks * W.T i ^ Cs)
      (Kg * W.T i ^ (1 : ℝ)) (max Kb 0) M₀ (Ks * W.T i ^ Cs) (Real.exp (-(W.H c i) ^ 2 / 4)) :=
    { shear := hSh
      auxiliaryResults₂ := hT
      reg := hReg
      ax := hax
      auxConst_nonneg := mul_nonneg auxConst_nonneg.le (Real.rpow_nonneg (Real.rpow_nonneg hT0.le _) _)
      hKa := mul_nonneg hKa.le (Real.rpow_nonneg hT0.le _)
      smallConst_nonneg := mul_nonneg hKs.le (Real.rpow_nonneg hT0.le _)
      hKg := mul_nonneg hKg.le (Real.rpow_nonneg hT0.le _)
      hKb := le_max_right _ _
      hKw := mul_nonneg hKs.le (Real.rpow_nonneg hT0.le _)
      hE := (Real.exp_pos _).le
      hH := Real.rpow_nonneg hT0.le _
      hT := hT0
      hY := Real.rpow_pos_of_pos hT0 _
      hι := hι
      hιy := hιy
      hy1 := by linarith
      hX := hX1
      hYX := by
        have hN' : (⌈e₁⌉₊ : ℝ) ≤ W.N := by exact_mod_cast le_of_max_le_right hN
        have hNA : (W.N : ℝ) ≤ ((W.N * c.A : ℕ) : ℝ) := by
          push_cast; nlinarith [(Nat.cast_nonneg W.N : (0:ℝ) ≤ W.N), (show (1:ℝ) ≤ c.A by exact_mod_cast hA1)]
        calc W.T i ^ e₁ ≤ W.T i ^ ((W.N * c.A : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1 ((Nat.le_ceil e₁).trans (hN'.trans hNA))
          _ = W.X i ^ c.A := by rw [Real.rpow_natCast, TowerWithFamilies.X, ← pow_mul]
      hXA := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by
          have : (1 : ℝ) ≤ c.A := by exact_mod_cast hA1
          linarith)
      legs := hlegs
      fa₀ := (hfinY (W.T i ^ e₁)).subset fun p hp => by
        by_contra h; exact hp (hsrc.2 p (not_le.1 h))
      finiteSupport₂ := fun l => (hfinY (W.X i ^ c.A)).subset fun p hp => ((hlegs.2.2.2.2 l).2 p hp).2
      finite_support_medium := fun k => (hfinY (W.X i ^ (1 / 2 : ℝ))).subset fun p hp =>
        ((hlegs.2.2.2.1 (med k) (by simp)).2 p hp).2
      fin := hM'.1
      hIn := fun ξ h => (hM'.2.2.1 ξ h).1
      hImB := fun ξ h q hq => ((hM'.2.2.1 ξ h).2.2 q hq).2
      absD := hKFiniteCoefficientDecay i
      absB := fun γ ξ ξ₁ x x₁ h1 h2 h3 => (hA' γ ξ ξ₁ x x₁ h1 h2 h3).2
      sameD := fun ξ h => ⟨(hS' ξ h).1, fun ξ₁ h₁ => ((hS' ξ h).2.2 ξ₁ h₁).1⟩
      sameB := fun ξ h ξ₁ h₁ w h0 h1 h2 => ((hS' ξ h).2.2 ξ₁ h₁).2 w h0 h1 h2
      sameW := fun ξ h w h0 h1 h2 => (hS' ξ h).2.1 w h0 h1 h2
      h63 := h63'
      legB := hL'
      ball := fun α ξ' h => hBall i m ξ' α a₀ hm hsrc.1 h
      ballB := fun a' h => (hKb' a' h).trans (le_max_left _ _)
      Γ1 := hΓ
      Γint := fun α ξ' => by rw [hint]; simp [hΓ]
      meas := fun d κ ρ x hκ hx => hM'.2.2.2 nB e₁ m r n a₀ med lg d κ ρ x hm hlegs hκ hx }
  have hQ := env.main hKc e₂ d hv a hinactive
  refine hQ.trans ?_
  have hcb0 : 0 ≤ cb := by
    have := abs_nonneg (e₁ * C63); have := abs_nonneg Cs; have := abs_nonneg Cm
    have : 0 ≤ 3 * c.y * e₂ := by have : (0:ℝ) ≤ e₂ := he₂; positivity
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    have : 0 ≤ c.C₁ := by linarith [hax.A1.2.1]
    simp only [hcb]; linarith
  have hTcb : 1 ≤ W.T i ^ cb := Real.one_le_rpow hT1 hcb0
  have hKbig1 : 1 ≤ Kbig := by
    have := le_max_right Kb 0
    simp only [hKbig]; linarith
  set Z := Kbig * W.T i ^ cb with hZ
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hKbig1 hTcb
  have hle : ∀ {K a : ℝ}, 0 ≤ K → a ≤ cb → K * W.T i ^ a ≤ K * W.T i ^ cb := fun hK ha =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ha) hK
  have hcbge : ∀ {x : ℝ}, x ≤ cb → x ≤ cb := fun h => h
  have hc1 : (1 : ℝ) ≤ cb := by
    have := abs_nonneg (e₁ * C63); have := abs_nonneg Cs; have := abs_nonneg Cm
    have : 0 ≤ 3 * c.y * e₂ := by have : (0:ℝ) ≤ e₂ := he₂; positivity
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    have : 0 ≤ c.C₁ := by linarith [hax.A1.2.1]
    simp only [hcb]; linarith
  have hmaxKb : max Kb 0 ≤ Kbig := by
    have := le_max_right Kb 0
    simp only [hKbig]; linarith
  have e63 : (W.T i ^ e₁) ^ C63 = W.T i ^ (e₁ * C63) := (Real.rpow_mul hT0.le _ _).symm
  have hc63 : e₁ * C63 ≤ cb := by
    have := le_abs_self (e₁ * C63); have := abs_nonneg Cs; have := abs_nonneg Cm
    have : 0 ≤ 3 * c.y * e₂ := by have : (0:ℝ) ≤ e₂ := he₂; positivity
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    have : 0 ≤ c.C₁ := by linarith [hax.A1.2.1]
    simp only [hcb]; linarith
  have hcs : Cs ≤ cb := by
    have := abs_nonneg (e₁ * C63); have := le_abs_self Cs; have := abs_nonneg Cm
    have : 0 ≤ 3 * c.y * e₂ := by have : (0:ℝ) ≤ e₂ := he₂; positivity
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    have : 0 ≤ c.C₁ := by linarith [hax.A1.2.1]
    simp only [hcb]; linarith
  have hcm : Cm ≤ cb := by
    have := abs_nonneg (e₁ * C63); have := abs_nonneg Cs; have := le_abs_self Cm
    have : 0 ≤ 3 * c.y * e₂ := by have : (0:ℝ) ≤ e₂ := he₂; positivity
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    have : 0 ≤ c.C₁ := by linarith [hax.A1.2.1]
    simp only [hcb]; linarith
  have hce2 : e₂ * (3 * c.y) ≤ cb := by
    have := abs_nonneg (e₁ * C63); have := abs_nonneg Cs; have := abs_nonneg Cm
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    have : 0 ≤ c.C₁ := by linarith [hax.A1.2.1]
    simp only [hcb]; nlinarith
  have hcN : 1 + (W.N : ℝ) * (c.y / 2) ≤ cb := by
    have := abs_nonneg (e₁ * C63); have := abs_nonneg Cs; have := abs_nonneg Cm
    have : 0 ≤ 3 * c.y * e₂ := by have : (0:ℝ) ≤ e₂ := he₂; positivity
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    have : 0 ≤ c.C₁ := by linarith [hax.A1.2.1]
    simp only [hcb]; nlinarith
  have hcC : c.C₁ ≤ cb := by
    have := abs_nonneg (e₁ * C63); have := abs_nonneg Cs; have := abs_nonneg Cm
    have : 0 ≤ 3 * c.y * e₂ := by have : (0:ℝ) ≤ e₂ := he₂; positivity
    have : 0 ≤ (W.N : ℝ) * c.y := by positivity
    simp only [hcb]; linarith
  have hT1' : W.T i ^ (1 : ℝ) ≤ W.T i ^ cb := Real.rpow_le_rpow_of_exponent_le hT1 hc1
  have hpOneLe : (W.T i ^ e₂) ^ (3 * c.y) * Jk ≤ Z := by
    rw [← Real.rpow_mul hT0.le, mul_comm]
    exact le_Z hT1 hJk0 (by simp only [hKbig]; linarith [le_max_right Kb 0]) hce2
  have hcard : (env.KindFamilies.card : ℝ) ≤ Z ^ m := by
    have e1 : env.KindFamilies.card = env.fin.toFinset.card ^ m := by simp [Env.KindFamilies, Fintype.card_piFinset]
    have hnc : (env.fin.toFinset.card : ℝ) ≤ Km * W.T i ^ Cm := by
      rw [← Set.ncard_eq_toFinset_card _ env.fin]; exact hM'.2.1
    rw [e1]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hnc.trans (le_Z hT1 hKm.le
      (by simp only [hKbig]; linarith [le_max_right Kb 0]) hcm)) m
  have hboundOne : 1 + Ka * W.T i ^ (1 : ℝ) + Ks * W.T i ^ Cs + K63 * (W.T i ^ e₁) ^ C63 ≤ Z := by
    rw [e63]
    have h1 := hle hKa.le hc1; have h2 := hle hKs.le hcs; have h3 := hle auxConst_nonneg.le hc63
    have h4 : (1 + Ka + Ks + K63) * W.T i ^ cb ≤ Z :=
      mul_le_mul_of_nonneg_right (by simp only [hKbig]; linarith [le_max_right Kb 0]) (le_trans zero_le_one hTcb)
    calc 1 + Ka * W.T i ^ (1 : ℝ) + Ks * W.T i ^ Cs + K63 * W.T i ^ (e₁ * C63)
        ≤ 1 * W.T i ^ cb + Ka * W.T i ^ cb + Ks * W.T i ^ cb + K63 * W.T i ^ cb :=
          add_le_add (add_le_add (add_le_add (by rw [one_mul]; exact hTcb) h1) h2) h3
      _ = (1 + Ka + Ks + K63) * W.T i ^ cb := by ring
      _ ≤ Z := h4
  have hboundTwo : Kg * W.T i ^ (1 : ℝ) + K63 * (W.T i ^ e₁) ^ C63 ≤ Z := by
    rw [e63]
    have h1 := hle hKg.le hc1; have h3 := hle auxConst_nonneg.le hc63
    have h4 : (Kg + K63) * W.T i ^ cb ≤ Z :=
      mul_le_mul_of_nonneg_right (by simp only [hKbig]; linarith [le_max_right Kb 0]) (le_trans zero_le_one hTcb)
    calc Kg * W.T i ^ (1 : ℝ) + K63 * W.T i ^ (e₁ * C63) ≤ Kg * W.T i ^ cb + K63 * W.T i ^ cb := add_le_add h1 h3
      _ = (Kg + K63) * W.T i ^ cb := by ring
      _ ≤ Z := h4
  have hboundThree : Kg * W.T i ^ (1 : ℝ) ≤ Z :=
    le_Z hT1 hKg.le (by simp only [hKbig]; linarith [le_max_right Kb 0]) hc1
  have hboundFour : Kg * W.T i ^ (1 : ℝ) * W.X i ^ (c.y / 2) ≤ Z := by
    have eX : W.X i ^ (c.y / 2) = W.T i ^ ((W.N : ℝ) * (c.y / 2)) := by
      rw [TowerWithFamilies.X, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    rw [eX, mul_assoc, ← Real.rpow_add hT0]
    exact le_Z hT1 hKg.le (by simp only [hKbig]; linarith [le_max_right Kb 0]) hcN
  have hboundFive : Ks * W.T i ^ Cs ≤ Z :=
    le_Z hT1 hKs.le (by simp only [hKbig]; linarith [le_max_right Kb 0]) hcs
  have hboundSix : max Kb 0 ≤ Z := by
    calc max Kb 0 ≤ Kbig := hmaxKb
      _ = Kbig * 1 := (mul_one _).symm
      _ ≤ Z := mul_le_mul_of_nonneg_left hTcb (by linarith)
  have hboundSeven : 1 + 52 * W.H c i ≤ Z := by
    have hHc : W.H c i ≤ W.T i ^ cb := Real.rpow_le_rpow_of_exponent_le hT1 hcC
    have h53 : 53 * W.T i ^ cb ≤ Z := mul_le_mul_of_nonneg_right
      (by simp only [hKbig]; linarith [le_max_right Kb 0]) (le_trans zero_le_one hTcb)
    calc 1 + 52 * W.H c i ≤ 1 * W.T i ^ cb + 52 * W.T i ^ cb :=
          add_le_add (by rw [one_mul]; exact hTcb) (mul_le_mul_of_nonneg_left hHc (by norm_num))
      _ = 53 * W.T i ^ cb := by ring
      _ ≤ Z := h53
  have hs : Fintype.card d.s ≤ r := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans (by simp)
  have hr : r ≤ 2 * c.A := hlegs.1
  have hn : n ≤ nB := by have := hlegs.2.1; simpa using this
  have hmm : m * m ≤ c.R * c.R := Nat.mul_le_mul hm hm
  have hN : Fintype.card d.s + m + m * m + m + r + n + m + 1 + 2 * m ≤ Nf := by simp only [hNf]; omega
  have hX0 : 0 ≤ W.X i := by linarith
  refine (arith _ _ _ _ _ _ _ _ _ _ _ _ Z m r n (Fintype.card d.s) Nf
    (by positivity) (Nat.cast_nonneg _) (by linarith) (by linarith [env.hKa, env.smallConst_nonneg, env.auxConst_nonneg])
    (by linarith [env.hKg, env.auxConst_nonneg]) env.hKg (mul_nonneg env.hKg (Real.rpow_nonneg hX0 _)) env.hKw env.hKb
    (by linarith [env.hH]) env.hE hZ1 (c0_le _) hpOneLe hcard (by linarith) hboundOne hboundTwo hboundThree hboundFour hboundFive hboundSix hboundSeven hN).trans ?_
  have hg := hTg' (W.T i) hTg2
  rw [hZ, mul_pow, ← Real.rpow_natCast (W.T i ^ cb), ← Real.rpow_mul hT0.le]
  exact hg
end ArtinGaloisProofs.IdlePieceShift
