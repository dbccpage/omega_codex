import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.MeanContinuation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomialMeanBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PoleFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowRankBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl

theorem th_pos (R : ℕ) : 0 < th R := by unfold th; positivity

theorem T_ge_one {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower k) (e : ℕ) : 1 ≤ Tw.T e := by
  unfold ArtinGalois.FieldTowers.Tower.T
  rw [← Finset.prod_const_one]
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => one_le_pow₀ ?_
  linarith [ArtinGaloisProofs.e_moments.two_le_q w]

theorem Cc_ge_one {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) :
    1 ≤ Cc π t := by
  unfold Cc
  calc (1 : ℝ) = ∏ _a : Fin m, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => by
      have h1 : (1 : ℝ) ≤ (base T).cond (π a) := ArtinGaloisProofs.a4c.cond_ge_one _
      have h2 : (1 : ℝ) ≤ 1 + |t a| := by linarith [abs_nonneg (t a)]
      nlinarith

theorem one_le_prod_conductor_mul {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → Form k) (s : Fin m → ℂ) :
    1 ≤ ∏ b, (base T).cond (π b) * (1 + ‖s b‖) := by
  calc (1 : ℝ) = ∏ _a : Fin m, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => by
      have h1 : (1 : ℝ) ≤ (base T).cond (π a) := ArtinGaloisProofs.a4c.cond_ge_one _
      have h2 : (1 : ℝ) ≤ 1 + ‖s a‖ := by linarith [norm_nonneg (s a)]
      nlinarith

theorem P_le {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → Form k) (σ θ : ℝ) (hσ : 0 ≤ σ)
    (hθ : 0 ≤ θ) (t : Fin m → ℝ) (s : Fin m → ℂ) (hs : ∀ j, ‖s j - line σ t j‖ ≤ θ) :
    ∏ b, (base T).cond (π b) * (1 + ‖s b‖) ≤ (1 + σ + θ) ^ m * Cc (B := base T) π t := by
  unfold Cc
  rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun b _ => ?_) fun b _ => ?_
  · have h1 : (1 : ℝ) ≤ (base T).cond (π b) := ArtinGaloisProofs.a4c.cond_ge_one _
    positivity
  · have h1 : (1 : ℝ) ≤ (base T).cond (π b) := ArtinGaloisProofs.a4c.cond_ge_one _
    have hw : ‖line σ t b‖ ≤ σ + |t b| := by
      unfold line
      calc ‖(σ : ℂ) + t b * I‖ ≤ ‖(σ : ℂ)‖ + ‖(t b : ℂ) * I‖ := norm_add_le _ _
        _ = σ + |t b| := by rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hσ]
    have hsb : ‖s b‖ ≤ σ + |t b| + θ := by
      have := norm_le_insert' (s b) (line σ t b)
      linarith [hs b]
    have ht := abs_nonneg (t b)
    have : 1 + ‖s b‖ ≤ (1 + σ + θ) * (1 + |t b|) := by nlinarith
    calc (base T).cond (π b) * (1 + ‖s b‖) ≤ (base T).cond (π b) * ((1 + σ + θ) * (1 + |t b|)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = (1 + σ + θ) * ((base T).cond (π b) * (1 + |t b|)) := by ring

theorem err_bd (X K₀ B c δ : ℝ) (r : ℕ) (hX : 1 ≤ X) (hB : 5 * (((r : ℝ) + 6 / 5) * c + δ) ≤ B) :
    K₀ * X ^ (((r + 1 : ℕ) : ℝ) * B) * (X ^ ((r : ℝ) + 6 / 5)) ^ (c - B) ≤ max 0 K₀ * X ^ (-δ) := by
  have hX0 : 0 < X := by linarith
  rw [← Real.rpow_mul hX0.le, mul_assoc, ← Real.rpow_add hX0]
  have he : ((r + 1 : ℕ) : ℝ) * B + ((r : ℝ) + 6 / 5) * (c - B) ≤ -δ := by push_cast; nlinarith
  calc K₀ * X ^ (((r + 1 : ℕ) : ℝ) * B + ((r : ℝ) + 6 / 5) * (c - B))
      ≤ max 0 K₀ * X ^ (((r + 1 : ℕ) : ℝ) * B + ((r : ℝ) + 6 / 5) * (c - B)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX0.le _)
    _ ≤ max 0 K₀ * X ^ (-δ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX he) (le_max_left _ _)

theorem main_bd (K₁ P Cc' T X C₂ C₃ e1 e2 a : ℝ) (m' R : ℕ) (hP : 1 ≤ P) (hPle : P ≤ a ^ m' * Cc') (ha : 1 ≤ a)
    (hm : m' ≤ R) (hC : 1 ≤ Cc') (hT : 1 ≤ T) (hX : 1 ≤ X) (he : e1 ≤ e2) :
    K₁ * P ^ C₂ * T ^ C₃ * X ^ e1 ≤
      max 0 K₁ * a ^ ((R : ℝ) * max C₂ 0) * Cc' ^ max C₂ 0 * T ^ max C₃ 0 * X ^ e2 := by
  have hD : 0 ≤ max C₂ 0 := le_max_right _ _
  have h1 : P ^ C₂ ≤ a ^ ((R : ℝ) * max C₂ 0) * Cc' ^ max C₂ 0 := by
    calc P ^ C₂ ≤ P ^ max C₂ 0 := Real.rpow_le_rpow_of_exponent_le hP (le_max_left _ _)
      _ ≤ (a ^ m' * Cc') ^ max C₂ 0 := Real.rpow_le_rpow (by linarith) hPle hD
      _ = (a ^ m') ^ max C₂ 0 * Cc' ^ max C₂ 0 := Real.mul_rpow (by positivity) (by linarith)
      _ = a ^ ((m' : ℝ) * max C₂ 0) * Cc' ^ max C₂ 0 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ a ^ ((R : ℝ) * max C₂ 0) * Cc' ^ max C₂ 0 := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha ?_) (Real.rpow_nonneg (by linarith) _)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hD
  have h2 : T ^ C₃ ≤ T ^ max C₃ 0 := Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _)
  have h3 : X ^ e1 ≤ X ^ e2 := Real.rpow_le_rpow_of_exponent_le hX he
  have p1 : 0 ≤ P ^ C₂ := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ T ^ C₃ := Real.rpow_nonneg (by linarith) _
  have p3 : 0 ≤ X ^ e1 := Real.rpow_nonneg (by linarith) _
  have p4 : 0 ≤ T ^ max C₃ 0 := Real.rpow_nonneg (by linarith) _
  have p5 : 0 ≤ a ^ ((R : ℝ) * max C₂ 0) * Cc' ^ max C₂ 0 :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hK : K₁ * P ^ C₂ * T ^ C₃ * X ^ e1 ≤ max 0 K₁ * P ^ C₂ * T ^ C₃ * X ^ e1 := by
    have := mul_le_mul_of_nonneg_right (le_max_right 0 K₁) (mul_nonneg (mul_nonneg p1 p2) p3)
    simpa [mul_assoc] using this
  refine hK.trans ?_
  have hK0 : 0 ≤ max 0 K₁ := le_max_left _ _
  calc max 0 K₁ * P ^ C₂ * T ^ C₃ * X ^ e1
      = max 0 K₁ * (P ^ C₂ * (T ^ C₃ * X ^ e1)) := by ring
    _ ≤ max 0 K₁ * ((a ^ ((R : ℝ) * max C₂ 0) * Cc' ^ max C₂ 0) * (T ^ max C₃ 0 * X ^ e2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul h2 h3 p3 p4) (mul_nonneg p2 p3) p5) hK0
    _ = _ := by ring

theorem reg_neg {m : ℕ} (ϑ : ℝ) (s : Fin m → ℂ) (hs : ∀ a, |(s a).re| < ϑ / 8) : Reg ϑ 0 (s, -s) := by
  refine ⟨fun a => by simpa using hs a, fun a => ?_⟩
  have := (abs_lt.1 (hs a)).2
  simp only [Pi.neg_apply, neg_re, neg_zero, zero_sub]
  linarith

theorem polydisc_exponent_le (R r r' : ℕ) (hr' : r' ≤ R) :
    (r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20 ≤ (r' : ℝ) * (th R / 10) - th R / 40 := by
  have hth := th_pos R
  have h1 : (r' : ℝ) * (th R / (100 * (R + 1))) ≤ th R / 100 := by
    have hR : (r' : ℝ) ≤ R + 1 := by exact_mod_cast Nat.le_succ_of_le hr'
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  nlinarith

theorem meanBound_of_maxPrinciple (hM : TestPolynomialLengthBound) (hT2 : MeanTest2) (hMP : MultivariableMaximumPrinciple) (hRB : ResBd) : MBd := by
  unfold MBd
  intro A R r hrR hP8 k _ _ k' L K _ _ hS T gc hb
  obtain ⟨C₂, C₃, nR, hR⟩ := hRB A k k' L K hS T gc hb R r hrR
  have hth := th_pos R
  refine ⟨th R / 40, by positivity, max C₂ 0, max C₃ 0, fun η hη C => ?_⟩
  obtain ⟨nT, hT⟩ := hT2 A R r hrR hP8 k k' L K hS T gc hb η hη C
  obtain ⟨nM, hMm⟩ := hM A R r hrR hP8 k k' L K hS T gc hb η hη C
  obtain ⟨nL, hL6⟩ := A.l6 k k' L K hS T gc hb R
  have hstar := (A.b41 k k' L K hS T gc hb).2
  refine ⟨max (max nR nT) (max nM nL), fun n hn O => ?_⟩
  have hnR : nR ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnT : nT ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnM : nM ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnL : nL ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨M₁a, hTa⟩ := hT n hnT O
  obtain ⟨M₁b, hMa⟩ := hMm n hnM O
  obtain ⟨OL, hL6'⟩ := hL6 n hnL
  refine ⟨max M₁a M₁b, fun M₀ hM₀ => ?_⟩
  obtain ⟨g₁, hTb⟩ := hTa M₀ (le_trans (le_max_left _ _) hM₀)
  obtain ⟨g₂, hMb⟩ := hMa M₀ (le_trans (le_max_right _ _) hM₀)
  refine ⟨max g₁ g₂, fun Tw hN hg hlev G hSp hLex M Ω hM0 hM2 hL74 c x => ?_⟩
  obtain ⟨O₁, hMT⟩ := hTb Tw hN (le_trans (le_max_left _ _) hg) hlev G hSp hLex
  have hmem := hMb Tw hN (le_trans (le_max_right _ _) hg) hlev G hSp hLex M Ω hM0 hM2 hL74 c x
  obtain ⟨KL, hKL⟩ := hL6' Tw hN 0
  have hθ : 0 < th R / (100 * (R + 1)) := by positivity
  have hθ100 : th R / (100 * (R + 1)) ≤ th R / 100 :=
    div_le_div_of_nonneg_left hth.le (by positivity) (by nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
  have hθσ : th R / (100 * (R + 1)) ≤ th R / 10 := hθ100.trans (by linarith)
  choose ρf hρf hyp215 using fun m' : ℕ => hMP m' (th R / (100 * (R + 1))) hθ
  obtain ⟨ρ₀, hρ₀, hρ₀le⟩ : ∃ ρ₀ > (0 : ℝ), ∀ m' ≤ R, ρ₀ ≤ ρf m' := by
    refine ⟨(Finset.range (R + 1)).inf' ⟨0, by simp⟩ ρf, (Finset.lt_inf'_iff _).2 fun m' _ => hρf m',
      fun m' hm' => Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hm'))⟩
  obtain ⟨K₁, hK₁⟩ := hR n hnR Tw hN c x ρ₀ hρ₀
  obtain ⟨K₀, hK₀⟩ := hMT c x (th R / 10) (th R / (100 * (R + 1))) (th R / 10 + th R / (100 * (R + 1)) + 1)
    (max (th R / 10 + th R / (100 * (R + 1)) + 1)
      (5 * (((r : ℝ) + 6 / 5) * (th R / 10 + th R / (100 * (R + 1)) + O₁) + th R / 40)))
    hθ hθ100 hθσ le_rfl (le_max_left _ _)
  refine ⟨max 0 K₁ * (1 + th R / 10 + th R / (100 * (R + 1))) ^ ((R : ℝ) * max C₂ 0) + max 0 K₀,
    by positivity, 0, fun i _ r' hr' c' t => ?_⟩
  have hr'R : r' ≤ R := le_of_lt (lt_of_le_of_lt (Finset.mem_Icc.1 hr').2 hrR)
  have hm' : c'.1.val ≤ R := le_trans (Nat.le_of_lt_succ c'.1.isLt) hr'R
  have hrk : ∑ b, (base T).rank (c'.2.1 b) ≤ R := by rw [c'.2.2]; exact hr'R
  have hrk2 : ∑ b, (base T).rank (conjugateDualForm (c'.2.1 b)) ≤ 2 * R := by
    have : ∑ b, (base T).rank (conjugateDualForm (c'.2.1 b)) = ∑ b, (base T).rank (c'.2.1 b) :=
      Finset.sum_congr rfl fun b _ => (hstar (c'.2.1 b)).2.1
    omega
  have hTi : 1 ≤ (W0 T Tw n gc).T i := T_ge_one Tw.toTower i.1
  have hXi : 1 ≤ (W0 T Tw n gc).X i := one_le_pow₀ hTi
  have hY : 1 ≤ Ytr T Tw n gc r i := Real.one_le_rpow hXi (by positivity)
  have h3Y : 1 ≤ 3 * Ytr T Tw n gc r i := by linarith
  obtain ⟨g, hg, -⟩ := hKL i (3 * Ytr T Tw n gc r i) h3Y _ (hmem i) c'.1 c'.1 c'.2.1
    (fun b => conjugateDualForm (c'.2.1 b)) hrk hrk2
  have hex : ∃ G, IsMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) c'.2.1
      (fun a => (base T).star (c'.2.1 a)) G := ⟨g, hg⟩
  have hline : ∀ a, (line (th R / 10) t a).re = th R / 10 := fun a => by simp [line]
  rw [mean_eq_continuedMean _ _ _ _ _ _ hex (fun a => by rw [hline, abs_of_pos (by positivity)]; linarith)]
  have hCc := Cc_ge_one T c'.2.1 t
  refine hyp215 c'.1 (fun s => ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) c'.2.1 s)
    (line (th R / 10) t) _ ⟨{s | ∀ j, |(s j).re| < th R / 8}, ?_, ?_, ?_⟩ ?_
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (Complex.continuous_re.comp (continuous_apply j)).abs continuous_const
  · intro s hs j
    have h1 : |(s j - line (th R / 10) t j).re| ≤ th R / (100 * (R + 1)) :=
      (Complex.abs_re_le_norm _).trans (hs j)
    rw [Complex.sub_re, hline] at h1
    have := abs_sub_abs_le_abs_sub (s j).re (th R / 10)
    rw [abs_of_pos (by positivity : (0 : ℝ) < th R / 10)] at this
    linarith
  · have hfun : (fun s => ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) c'.2.1 s) =
        fun s => hex.choose (s, -s) := funext fun s => by unfold ContinuedMean; rw [dif_pos hex]
    rw [hfun]
    refine hex.choose_spec.1.comp (differentiable_id.prodMk differentiable_id.neg).differentiableOn ?_
    intro s hs
    exact ⟨0, le_rfl, reg_neg _ s hs⟩
  · intro s hs hsep
    have hbox : ∀ j, |(s j).re - th R / 10| ≤ th R / (100 * (R + 1)) := by
      intro j
      have := (Complex.abs_re_le_norm _).trans (hs j)
      rwa [Complex.sub_re, hline] at this
    have e1 := hK₀ i (Ytr T Tw n gc r i) hY c'.1 c'.2.1 hrk s hbox
    have e2 := hK₁ i r' hr' c' s hbox (fun j j' h => (hρ₀le _ hm').trans (hsep j j' h))
    have e1' : K₀ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) *
          max (th R / 10 + th R / (100 * (R + 1)) + 1)
            (5 * (((r : ℝ) + 6 / 5) * (th R / 10 + th R / (100 * (R + 1)) + O₁) + th R / 40))) *
        Ytr T Tw n gc r i ^ (th R / 10 + th R / (100 * (R + 1)) + O₁ -
          max (th R / 10 + th R / (100 * (R + 1)) + 1)
            (5 * (((r : ℝ) + 6 / 5) * (th R / 10 + th R / (100 * (R + 1)) + O₁) + th R / 40))) ≤
        max 0 K₀ * (W0 T Tw n gc).X i ^ (-(th R / 40)) :=
      err_bd _ K₀ _ _ _ r hXi (le_max_right _ _)
    have e2' := main_bd K₁ _ _ _ _ C₂ C₃ _ _ (1 + th R / 10 + th R / (100 * (R + 1))) c'.1 R
      (one_le_prod_conductor_mul T c'.2.1 s) (P_le T c'.2.1 (th R / 10) _ (by positivity) hθ.le t s hs)
      (by linarith) hm' hCc hTi hXi (polydisc_exponent_le R r r' hr'R)
    have hQ1 : 1 ≤ Cc c'.2.1 t ^ max C₂ 0 := Real.one_le_rpow hCc (le_max_right _ _)
    have hQ2 : 1 ≤ (W0 T Tw n gc).T i ^ max C₃ 0 := Real.one_le_rpow hTi (le_max_right _ _)
    have hQ3 : (W0 T Tw n gc).X i ^ (-(th R / 40)) ≤ (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10) - th R / 40) :=
      Real.rpow_le_rpow_of_exponent_le hXi (by linarith [(by positivity : (0 : ℝ) ≤ r' * (th R / 10))])
    have hX0 : 0 ≤ (W0 T Tw n gc).X i ^ (-(th R / 40)) := Real.rpow_nonneg (by linarith) _
    have e3 : (W0 T Tw n gc).X i ^ (-(th R / 40)) ≤ Cc c'.2.1 t ^ max C₂ 0 * (W0 T Tw n gc).T i ^ max C₃ 0 *
        (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10) - th R / 40) := by
      calc (W0 T Tw n gc).X i ^ (-(th R / 40)) = 1 * 1 * (W0 T Tw n gc).X i ^ (-(th R / 40)) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul hQ1 hQ2 zero_le_one (by linarith)) hQ3 hX0 (by positivity)
    have tri := norm_le_insert' (ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) c'.2.1 s)
      (((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x c'.2.1 s
        (line (th R / 10 + th R / (100 * (R + 1)) + 1) t))
    have hK0 : 0 ≤ max 0 K₀ := le_max_left _ _
    have e4 := mul_le_mul_of_nonneg_left e3 hK0
    nlinarith


end ArtinGaloisProofs.LowRankBound
