import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.NormBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.BiasBounds.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.ShiftedNormBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegCutIntegral
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.FormalExponentialFacts

theorem X_eq {B : Base} (W : TowerWithFamilies B) (i : W.Fam) : W.X i = W.T i ^ (W.N : ℝ) := by
  rw [TowerWithFamilies.X, Real.rpow_natCast]

theorem main (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) : ArtinGalois.AuxiliaryFactorMean.LegCutAsLineIntegral := by
  obtain ⟨⟨hM, -, hPo, -, -, -, -⟩, hE31, hCI, -, -, hE61, -⟩ := id hT
  have hE71 := ArtinGaloisProofs.BiasLengthSymmetrySize.e71 hT (ArtinGalois.MeanValueTheory.mass_holds hT)
  unfold ArtinGalois.AuxiliaryFactorMean.LegCutAsLineIntegral ArtinGalois.LabelledConfigurationBounds.Ord
  intro c
  refine ⟨0, fun e₁ he₁ => ⟨0, fun e₂ he₂ => ?_⟩⟩
  obtain ⟨C', hC'⟩ := hE71 c e₂ he₂
  refine ⟨⌈2 * (e₂ + |C'| + 1) + e₁ + 2⌉₊, fun B W hN hAx nB => ?_⟩
  have hP := hAx.pl
  have hA3 := hAx.a3
  have hPi := hPo B c W hP hA3
  have := hPi.1
  obtain ⟨K₁, T₁, hK₁, hE⟩ := hC' B W hAx nB
  obtain ⟨Ka, hKa⟩ := (hE61 B c W hAx nB).1
  obtain ⟨Ks, hKs⟩ := hA3.sup
  have hA : (1 : ℝ) ≤ c.A := by exact_mod_cast hAx.A1.1
  set σ₁ : ℝ := 1 + 1 / (c.A : ℝ) with hσ₁
  have hσ1 : 1 < σ₁ := by
    have : 0 < 1 / (c.A : ℝ) := by positivity
    linarith
  have hZ : Summable fun p : B.P => (nm p : ℝ) ^ (-σ₁) := (hM B.toPlaces hP).2.2.1 σ₁ hσ1
  set Zs := ∑' p : B.P, (nm p : ℝ) ^ (-σ₁) with hZs_def
  have hZs : 0 ≤ Zs := tsum_nonneg fun p => by positivity
  set Ik := ∫ t : ℝ, ‖kk ((σ₁ : ℂ) + t * I)‖ with hIk_def
  have hIk : 0 ≤ Ik := integral_nonneg fun _ => norm_nonneg _
  set Ka' := max Ka 0 with hKa'_def
  have hKa0 : 0 ≤ Ka' := le_max_right _ _
  set L := Ka' * Zs * ((W.N : ℝ) + 1) with hL_def
  have hL0 : 0 ≤ L := by positivity
  set Q := Ka' * Zs * Ka' with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  set Kb := max Ks 0 * K₁ with hKb_def
  have hKb0 : 0 ≤ Kb := mul_nonneg (le_max_right _ _) hK₁.le
  set M := 1 + L + Kb + Q with hM_def
  set E := Real.exp (L + Q / 2) with hE_def
  have hM1 : 1 ≤ M := by linarith
  refine ⟨Ik * E * M ^ nB + 1, max T₁ (max K₁ 2), by positivity, fun i hTi a ha r₁ r₂ k hr => ?_⟩
  have hT2 : 2 ≤ W.T i := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTi)
  have hTK : K₁ ≤ W.T i := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hTi)
  have hE' := hE i ((le_max_left _ _).trans hTi)
  have hT1 : 1 ≤ W.T i := by linarith
  have hT0 : 0 < W.T i := by linarith
  have hNr : 2 * (e₂ + |C'| + 1) + e₁ + 2 ≤ (W.N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hC'a := le_abs_self C'
  have hC'b := abs_nonneg C'
  have hX : W.X i = W.T i ^ (W.N : ℝ) := X_eq W i
  have hX1 : 1 ≤ W.X i := by rw [hX]; exact Real.one_le_rpow hT1 (by positivity)
  have hX0 : 0 < W.X i := by linarith
  have hX3 : 3 ≤ W.X i := by
    rw [hX]
    calc (3 : ℝ) ≤ W.T i ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hXA : W.X i ≤ W.X i ^ c.A := le_self_pow₀ hX1 (by have := hAx.A1.1; omega)
  have hTe : W.T i ^ e₁ ≤ W.X i ^ c.A :=
    (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : e₁ ≤ (W.N : ℝ))).trans (by rw [← hX]; exact hXA)
  have hXh : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; exact hXA)
  have hY0 : 0 < W.X i ^ (c.A - 1) := pow_pos hX0 _
  have heY : Real.exp 1 * W.X i ^ (c.A - 1) ≤ W.X i ^ c.A := by
    have : W.X i ^ c.A = W.X i * W.X i ^ (c.A - 1) := by
      rw [← pow_succ']; congr 1; have := hAx.A1.1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hY0.le
  have hXh' : W.X i ^ (1 / 2 : ℝ) = W.T i ^ ((W.N : ℝ) * (1 / 2)) := by rw [hX, ← Real.rpow_mul hT0.le]
  have hlT : K₁ * W.T i ^ e₂ ≤ W.T i ^ (e₂ + 1) := by
    rw [Real.rpow_add hT0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hTK (by positivity)
  have hTX : W.T i ^ (e₂ + 1) ≤ W.X i ^ (1 / 2 : ℝ) := by
    rw [hXh']; exact Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith)
  have hβ : ∀ p, W.X i ^ (1 / 2 : ℝ) < nm p → β W c i e₂ p ∈ W.Len i (nm p) := fun p hp =>
    (hPi.2 i).2.1 (by linarith [hlT, hTX] : K₁ * W.T i ^ e₂ ≤ nm p) ((hE'.1 p).1)
  have hnm : ∀ p : B.P, 0 < nm p := fun p => by have := ((hM B.toPlaces hP).1 p).2.2.2; omega
  have hnmR : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by have := hnm p; exact_mod_cast this
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hKa' : ∀ p, ‖a p‖ ≤ Ka' := fun p => by
    have hw0 : 0 ≤ (nm p : ℝ) ^ (-c.ϑ) := by positivity
    have hw1 : (nm p : ℝ) ^ (-c.ϑ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hnmR p) (by linarith)
    calc ‖a p‖ ≤ Ka * (nm p : ℝ) ^ (-c.ϑ) := hKa i a ha p
      _ ≤ Ka' * (nm p : ℝ) ^ (-c.ϑ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
      _ ≤ Ka' := mul_le_of_le_one_right hKa0 hw1
  set H := W.X i ^ c.A with hH
  have hx : ∀ p g, ‖W.x i p g‖ ≤ (W.N : ℝ) + 1 := fun p g => ((hPi.2 i).2.2.1 p g).2
  let P : W.Pt i → ℂ → ℂ := fun z u => W.NormalizedExponentialFunction i (sh (part 0 (W.T i ^ e₁) a) u) z.2 *
    ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u) z.2 ^ r₁ *
    (ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) z.2 - bias W c i e₂ (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) z) ^ r₂ *
    pr (sh (part (W.T i ^ e₁) H a) u) (sh (part (W.T i ^ e₁) H a) u) ^ k
  have hEv : ∀ (z : W.Pt i) (u : ℂ), HasAbsConvergentEval (sh (part 0 H a) u) (ev z (legSer W c i e₁ e₂ r₁ r₂ k)) (P z u) :=
    fun z u => ev_legSer hM hP hE31 W c i e₁ e₂ r₁ r₂ k a H hTe hXh z u
  have hPu : ∀ (z : W.Pt i) (t : ℝ), ‖P z ((σ₁ : ℂ) + t * I)‖ ≤ E * M ^ nB := by
    rintro ⟨o, g⟩ t
    set u : ℂ := (σ₁ : ℂ) + t * I with hu_def
    have hu : u.re = σ₁ := by simp [u]
    have sb : ∀ lo hi : ℝ, Summable (fun p => ‖sh (part lo hi a) u p‖) ∧ ∑' p, ‖sh (part lo hi a) u p‖ ≤ Ka' * Zs :=
      fun lo hi => sum_bd hZ (dat_bd hKa' hnm lo hi u hu)
    have hlf : ∀ lo hi : ℝ, ‖ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part lo hi a) u) g‖ ≤ L := fun lo hi =>
      (tsum_bd (sb lo hi).1 fun p => hx p g).trans (mul_le_mul_of_nonneg_right (sb lo hi).2 (by positivity))
    have hpr : ∀ lo hi : ℝ, ‖pr (sh (part lo hi a) u) (sh (part lo hi a) u)‖ ≤ Q := fun lo hi => by
      refine (tsum_bd (sb lo hi).1 fun p => ?_).trans (mul_le_mul_of_nonneg_right (sb lo hi).2 hKa0)
      refine (dat_bd hKa' hnm lo hi u hu (bar p)).trans (mul_le_of_le_one_right hKa0 ?_)
      exact Real.rpow_le_one_of_one_le_of_nonpos (hnmR _) (by linarith)
    have hvf := norm_Vf_le_exp W i g (hlf 0 (W.T i ^ e₁)) (hpr 0 (W.T i ^ e₁))
    have hb2 := hE'.2 (part (W.X i ^ (1 / 2 : ℝ)) H a) (tame_part ha _ _) u
      (Or.inr ⟨by rw [hu]; linarith, fun p hp => by
        simp only [part]; rw [if_neg (fun h => by linarith [h.2])]⟩)
    set f := bias W c i e₂ (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) with hf_def
    have hl1 : f ∈ W.Len i (W.T i ^ (e₂ + 1)) := (hPi.2 i).2.1 hlT hb2.1
    have hLc := (hPi.2 i).2.2.2.2.1 _ f hl1
    have hsup := hKs i _ (Real.one_le_rpow hT1 (by linarith)) _ (hLc.2.2.2.1 o) g
    have hnK := hLc.2.2.2.2.1 2 (by norm_num) o
    have hexp : W.T i ^ (e₂ + 1) * (W.T i ^ C' * W.X i ^ (-u.re / 2)) ≤ 1 := by
      rw [hu, hX, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hT1 ?_
      have : (W.N : ℝ) ≤ (W.N : ℝ) * σ₁ := le_mul_of_one_le_right (by positivity) hσ1.le
      nlinarith
    have hfb : ‖f (o, g)‖ ≤ Kb := by
      have hn0 : 0 ≤ W.integralLpNorm 2 fun g => f (o, g) := by unfold TowerWithFamilies.integralLpNorm; positivity
      calc ‖f (o, g)‖ ≤ Ks * W.T i ^ (e₂ + 1) * W.integralLpNorm 2 (fun g => f (o, g)) := hsup
        _ ≤ max Ks 0 * W.T i ^ (e₂ + 1) * W.nrm i 2 f := by
          gcongr
          exact le_max_left _ _
        _ ≤ max Ks 0 * W.T i ^ (e₂ + 1) * (K₁ * W.T i ^ C' * W.X i ^ (-u.re / 2)) := by
          gcongr
          exact hb2.2
        _ = Kb * (W.T i ^ (e₂ + 1) * (W.T i ^ C' * W.X i ^ (-u.re / 2))) := by rw [hKb_def]; ring
        _ ≤ Kb * 1 := mul_le_mul_of_nonneg_left hexp hKb0
        _ = Kb := mul_one _
    have hlb : ‖ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) g - f (o, g)‖ ≤ M :=
      (norm_sub_le _ _).trans (by linarith [hlf (W.X i ^ (1 / 2 : ℝ)) H])
    show ‖W.NormalizedExponentialFunction i (sh (part 0 (W.T i ^ e₁) a) u) g *
      ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u) g ^ r₁ *
      (ArtinGalois.AuxiliaryFactorMean.lf W i (sh (part (W.X i ^ (1 / 2 : ℝ)) H a) u) g - f (o, g)) ^ r₂ *
      pr (sh (part (W.T i ^ e₁) H a) u) (sh (part (W.T i ^ e₁) H a) u) ^ k‖ ≤ E * M ^ nB
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    calc _ ≤ E * M ^ r₁ * M ^ r₂ * M ^ k := by
          gcongr
          · linarith [hlf (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ))]
          · linarith [hpr (W.T i ^ e₁) H]
      _ = E * M ^ (r₁ + r₂ + k) := by rw [pow_add, pow_add]; ring
      _ ≤ E * M ^ nB := by gcongr
  have hι : 0 < 3 * W.ι i := by
    have : 0 < Real.log (W.T i) := Real.log_pos (by linarith)
    unfold TowerWithFamilies.ι TowerWithFamilies.𝓛; positivity
  have hYσ : (W.X i ^ (c.A - 1)) ^ σ₁ ≤ W.X i ^ (c.A : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    rw [Nat.cast_sub hAx.A1.1, hσ₁]
    have : ((c.A : ℝ) - 1) * (1 + 1 / (c.A : ℝ)) = c.A - 1 / c.A := by field_simp; ring
    push_cast
    rw [this]
    have : 0 < 1 / (c.A : ℝ) := by positivity
    linarith
  have hpt : ∀ z : W.Pt i, ‖cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1)) z‖ ≤
      (Ik * E * M ^ nB + 1) * W.X i ^ (c.A : ℝ) := by
    intro z
    rw [cut_part hM hP _ a hY0 heY]
    refine (cut_le hM hP hCI _ _ hY0 (by linarith : (0 : ℝ) < σ₁) z (P z) (fun t => hEv z _) (hPu z)).trans ?_
    have hXA0 : 0 ≤ W.X i ^ (c.A : ℝ) := by positivity
    calc (W.X i ^ (c.A - 1)) ^ σ₁ * Ik * (E * M ^ nB) ≤ W.X i ^ (c.A : ℝ) * Ik * (E * M ^ nB) := by gcongr
      _ ≤ (Ik * E * M ^ nB + 1) * W.X i ^ (c.A : ℝ) := by nlinarith
  refine ⟨cut_mem hM hP hPo hA3 (gr_legSer hM hP hPo hA3 e₁ e₂ r₁ r₂ k hβ) (tame_S hM hP ha) hY0 heY, ?_, ?_⟩
  · unfold TowerWithFamilies.nrm
    exact Real.iSup_le (fun o => nrmK_two_le_of_bound W (by positivity) fun g => hpt (o, g)) (by positivity)
  · intro z
    rw [cut_part hM hP _ a hY0 heY, cut_eq hM hP hCI _ _ hY0 hι z (P z) (fun t => hEv z _)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [P]
    ring

end ArtinGaloisProofs.LegCutIntegral
