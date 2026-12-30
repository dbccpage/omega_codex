import Gln.ArtinConjecture.GaloisFields.LFunctions.JointContinuation.ProductBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.JointContinuation.WeightedDecay
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.BlockClearingSplit
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGaloisProofs.A6Joint

theorem jAsm_holds : JointOfPieceContinuations := by
  intro gphi gflat gmean clr split hT hE hB
  have hy : Hyps := ⟨hT, hE, hB⟩
  intro B c Y p hA hY hC
  obtain ⟨y₁, hy₁, hy₁c, q7⟩ := (clr hy).1 B c Y p hA hY hC
  obtain ⟨y₂, hy₂, hy₂c, q8⟩ := (clr hy).2 B c Y p hA hY hC
  refine ⟨min y₁ y₂, lt_min hy₁ hy₂, (min_le_left _ _).trans hy₁c, 0, fun e₂ he₂ => ⟨0, fun e₃ he₃ => ⟨0,
    fun e₄ _ => ?_⟩⟩⟩
  obtain ⟨gm2, gm1, gm1', gm0⟩ := gmean hy
  obtain ⟨C1, hC1, P1⟩ := gphi hy B c Y p hA hY hC (hh B p.natDegree) e₂ e₃ he₂ he₃
  obtain ⟨C2, hC2, P2⟩ := gflat hy B c Y p hA hY hC (hh B p.natDegree) e₂ e₃ he₂ he₃
  obtain ⟨C3, hC3, P3⟩ := gm2 B c Y p hA hY hC (hh B p.natDegree) e₂ e₃ he₂ he₃
  obtain ⟨C4, hC4, P4⟩ := gm1 B c Y p hA hY hC (hh B p.natDegree) e₂ e₃ he₂ he₃
  obtain ⟨C5, hC5, P5⟩ := gm1' B c Y p hA hY hC (hh B p.natDegree) e₂ e₃ he₂ he₃
  obtain ⟨C6, hC6, P6⟩ := gm0 B c Y p hA hY hC (hh B p.natDegree) e₂ e₃ he₂ he₃
  obtain ⟨C7, hC7, P7⟩ := q7 (hh B p.natDegree)
  obtain ⟨C8, hC8, P8⟩ := q8 (hh B p.natDegree)
  obtain ⟨Cm, hCm_def⟩ : ∃ Cm : ℝ, Cm = C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 := ⟨_, rfl⟩
  have hCm : 0 ≤ Cm := by rw [hCm_def]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * hh B p.natDegree + 5 := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = (n : ℝ) * Cm := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  refine ⟨⌈Cf⌉₊ + 2, 0, Cf, hCf0, ?_, fun W _ hW => ?_⟩
  · push_cast; linarith [Nat.le_ceil Cf]
  obtain ⟨K1, T1, hK1, L1⟩ := P1 W hW
  obtain ⟨K2, T2, hK2, L2⟩ := P2 W hW
  obtain ⟨K3, T3, hK3, L3⟩ := P3 W hW
  obtain ⟨K4, T4, hK4, L4⟩ := P4 W hW
  obtain ⟨K5, T5, hK5, L5⟩ := P5 W hW
  obtain ⟨K6, T6, hK6, L6⟩ := P6 W hW
  obtain ⟨K7, T7, hK7, L7⟩ := P7 W hW
  obtain ⟨K8, T8, hK8, L8⟩ := P8 W hW
  obtain ⟨K9, T9, hK9, L9⟩ := split hy B c Y p hA hY hC (hh B p.natDegree) W hW
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = 1 + K1 + K2 + K3 + K4 + K5 + K6 + K7 + K8 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm_def]; linarith
  refine ⟨4 * m ^ n, max T1 (max T2 (max T3 (max T4 (max T5 (max T6 (max T7 (max T8 T9))))))), by positivity,
    fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9⟩ := hi
  intro vdm ψ η j hadm u u' y' f cf k k' υ₁ α₁ υ₂ α₂ hu hu' hui hui' hy0 hy' hf hnf hk hk' hcf hxi
  have hψ : ∀ a, ψ a ∈ Y ∧ cd B (ψ a) ≤ W.T i := fun a => ⟨(hadm.2.2.2 a).1, (hadm.2.2.2 a).2.1⟩
  have hyc : y' ≤ c.y := hy'.trans ((min_le_left _ _).trans hy₁c)
  have std : Std W c i ψ Y c.y e₃ u u' y' f cf k k' :=
    ⟨hψ, hu, hu', hui, hui', hy0, hyc, hf, hnf, hk, hk', hcf, hxi⟩
  obtain ⟨Hφ, gφ, lφ⟩ := L1 i hi1 ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ std
  obtain ⟨Hfl, gfl, lfl⟩ := L2 i hi2 ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ std
  obtain ⟨H2, g2, l2⟩ := L3 i hi3 ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ std
  obtain ⟨H1, g1, l1⟩ := L4 i hi4 ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ std
  obtain ⟨H1', g1', l1'⟩ := L5 i hi5 ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ std
  obtain ⟨H0, g0, l0⟩ := L6 i hi6 ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ std
  obtain ⟨p₁, mon1, deg1, cl1⟩ := L7 i hi7 ψ u y' cf υ₁ α₁
    ⟨hψ, hu, hui, hy0, hy'.trans (min_le_left _ _), hcf, hxi⟩
  obtain ⟨p₂, mon2, deg2, cl2⟩ := L8 i hi8 ψ u' y' cf υ₂ α₂
    ⟨hψ, hu', hui', hy0, hy'.trans (min_le_right _ _), hcf, hxi⟩
  simp only [if_true, Bool.false_eq_true, if_false] at cl1 cl2
  refine ⟨p₁, p₂, mon1, deg1, mon2, deg2, ?_⟩
  have hT1 : 1 ≤ W.T i := by linarith [hW.T1 i]
  have hw1 : 1 ≤ 1 + |υ₁| := by linarith [abs_nonneg υ₁]
  have hw2 : 1 ≤ 1 + |υ₂| := by linarith [abs_nonneg υ₂]
  obtain ⟨U, hU_def⟩ : ∃ U : ℝ, U = (1 + |υ₁|) * (1 + |υ₂|) := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := hU_def ▸ one_le_mul_of_one_le_of_one_le hw1 hw2
  have hV1 : 1 + |υ₁| ≤ U := hU_def ▸ le_mul_of_one_le_right (by linarith) hw2
  have hV2 : 1 + |υ₂| ≤ U := hU_def ▸ le_mul_of_one_le_left (by linarith) hw1
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = m * W.T i ^ Cm * U ^ Cm := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ_def ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hm1 (Real.one_le_rpow hT1 hCm)) (Real.one_le_rpow hU1 hCm)
  have hU0 : 0 ≤ U := by linarith
  have gb : ∀ {K C : ℝ}, 0 < K → K ≤ m → 0 ≤ C → C ≤ Cm → ∀ {H : (Fin (hh B p.natDegree) → ℂ) → (Fin (hh B p.natDegree) → ℂ) → ℂ},
      Good (2 * W.ι i) (2 * y' + 2 * W.ι i) (K * W.T i ^ C * ((1 + |υ₁|) * (1 + |υ₂|)) ^ C) C H →
      Good (2 * W.ι i) (2 * y' + 2 * W.ι i) Q Cm H := fun hK hKm hC hCC _ g =>
    good_mono g (kb0 hK hT1 (hU_def ▸ hU0)) ((kb hK hKm hT1 (hU_def ▸ hU0) hU_def.symm.le hU1 hC hCC).trans_eq
      hQ_def.symm) hCC
  have hab : 2 * W.ι i ≤ 2 * y' + 2 * W.ι i := by linarith
  have hBd : 4 * Q ^ n = 4 * m ^ n * W.T i ^ Cf * U ^ Cf := by
    rw [hQ_def, mul_pow, mul_pow, hCf, mul_comm (n : ℝ) Cm, Real.rpow_mul_natCast (by linarith),
      Real.rpow_mul_natCast hU0]
    ring
  rw [← hU_def, ← hBd, hCf, hn]
  refine moves_of hab hQ1 hCm p₁ p₂ _ Hφ Hfl H2 H1 H1' H0 _ _
    (gb hK1 (by rw [hm_def]; linarith) hC1 (by rw [hCm_def]; linarith) gφ) (gb hK2 (by rw [hm_def]; linarith) hC2 (by rw [hCm_def]; linarith) gfl)
    (gb hK3 (by rw [hm_def]; linarith) hC3 (by rw [hCm_def]; linarith) g2) (gb hK4 (by rw [hm_def]; linarith) hC4 (by rw [hCm_def]; linarith) g1)
    (gb hK5 (by rw [hm_def]; linarith) hC5 (by rw [hCm_def]; linarith) g1') (gb hK6 (by rw [hm_def]; linarith) hC6 (by rw [hCm_def]; linarith) g0)
    (clears_mono cl1 (kb0 (U := 1 + |υ₁|) hK7 hT1 (by positivity)) ((kb (m := m) (Cm := Cm) (U := U) hK7 (by rw [hm_def]; linarith) hT1 (by positivity) hV1 hU1 hC7 (by rw [hCm_def]; linarith)).trans_eq hQ_def.symm)
      (by rw [hCm_def]; linarith))
    (clears_mono cl2 (kb0 (U := 1 + |υ₂|) hK8 hT1 (by positivity)) ((kb (m := m) (Cm := Cm) (U := U) hK8 (by rw [hm_def]; linarith) hT1 (by positivity) hV2 hU1 hC8 (by rw [hCm_def]; linarith)).trans_eq hQ_def.symm)
      (by rw [hCm_def]; linarith)) ?_
  intro z z' hz hz'
  have hs := L9 i hi9 ψ u u' y' cf υ₁ α₁ υ₂ α₂ z z' ⟨hψ, hu, hui, hy0, hyc, hcf, hxi⟩ hu' hui' hz hz'
  rw [lφ z z' hz hz', lfl z z' hz hz', l2 z z' hz hz', l1 z z' hz hz', l1' z z' hz hz', l0 z z' hz hz', ← hs]
  simp only [ReducedBracket₂, pPhi, Phi, pFlat, Flat, fourMeansPiece, pM1, powerWeightedMeanPiece, pM0, PowerWeightedFunction, aZ, starThetaCoefficients, tz, tz']
  ring

theorem splitN_holds : SplitN := by
  intro hy B c Y p _ hY _ h W hW
  have hQ : BarInvolutionNormFacts B.toPlaces := fun q => (hy.1.1.1 B.toPlaces hW.pl).1 q
  have hbo : BaseHypotheses B c.R := (ArtinGalois.MeanValueTheory.clearsLin_holds hy.1 (ArtinGalois.MeanValueTheory.clearsIndep_holds hy.1.1.1) B c W hW).1
  refine ⟨1, 0, one_pos, fun i _ => ?_⟩
  intro ψ u u' y' cf υ₁ α₁ υ₂ α₂ z z' hs _ _ _ _
  obtain ⟨hψ, _, _, hy0, _, _, hxi⟩ := hs
  have hι : 0 < W.ι i := by
    have hT := hW.T1 i
    have : 0 < Real.log (W.T i) := Real.log_pos (by linarith)
    unfold TowerWithFamilies.ι TowerWithFamilies.𝓛
    positivity
  have da := dec_theta W c hQ hbo hY ψ (fun a => (hψ a).1) i y' hy0 hι.le u (tz υ₁ α₁ z)
  have da' := dec_st hQ (dec_theta W c hQ hbo hY ψ (fun a => (hψ a).1) i y' hy0 hι.le u' (tz' υ₂ α₂ z'))
  have dJ := dec_J W c hQ hbo hW.a4 i cf y' hy0 fun ξ hξ => ⟨(hxi ξ hξ).1, (hxi ξ hξ).2.1⟩
  have s1 := dec_pair hQ da dJ (by linarith)
  have s2 := dec_pair hQ da' dJ (by linarith)
  unfold aZ starThetaCoefficients D pr
  rw [← Complex.exp_add, ← s1.tsum_add s2]
  congr 1
  refine tsum_congr fun q => ?_
  simp only [Pi.add_apply, add_mul]

end ArtinGalois.BlockClearingSplit
