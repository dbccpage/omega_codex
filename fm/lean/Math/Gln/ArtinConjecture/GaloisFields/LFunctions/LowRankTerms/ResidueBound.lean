import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.MatchedRank
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowRankBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl

theorem line_re {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) (a : Fin m) : (line σ t a).re = σ := by simp [line]
theorem line_im {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) (a : Fin m) : (line σ t a).im = t a := by simp [line]

theorem re_pt (a b : ℝ) : ((a : ℂ) + b * I).re = a := by simp
theorem im_pt (a b : ℝ) : ((a : ℂ) + b * I).im = b := by simp

theorem inv2pi_le (m : ℕ) : ‖((2 * Real.pi : ℂ) ^ m)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_pow]
  have hn2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [hn2π]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [Real.pi_gt_three]))

theorem continuedIntegrand_eq_zero_of_repeated {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ)
    (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (π' : Fin m' → Form k) (s : Fin m' → ℂ)
    (u : Fin m → ℂ) (a a' : Fin m) (hne : a ≠ a') (hπ : π a = π a') (hu : u a = u a') :
    PsiE T Tw n gc R i π x π' s u = 0 := by
  have hΔ : (∏ a₁, ∏ a₂, if a₁ ≠ a₂ ∧ π a₁ = π a₂ then u a₁ - u a₂ else 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ a') (by
      rw [if_pos ⟨hne, hπ⟩, hu, sub_self]))
  unfold PsiE
  simp only []
  rw [hΔ]
  simp

theorem resBd_of (hCP : ContPsi2) (hRE : ResExp2) : ResBd := by
  unfold ResBd
  intro A k _ _ k' L K _ _ hS T gc hb R r hrR
  obtain ⟨C₂c, C₃c, n₀c, hC⟩ := hCP A k k' L K hS T gc hb R
  refine ⟨C₂c * (th R / 10 + 1 - -(th R / 20)), C₃c, n₀c, fun n hn Tw hN c x ρ hρ => ?_⟩
  have hth := th_pos R
  have hθ : 0 < th R / (100 * (R + 1)) := by positivity
  have hθ100 : th R / (100 * (R + 1)) ≤ th R / 100 :=
    div_le_div_of_nonneg_left hth.le (by positivity) (by nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
  have hθσ : th R / (100 * (R + 1)) ≤ th R / 10 := hθ100.trans (by linarith)
  have hrk : ∑ a, (base T).rank (c.2.1 a) ≤ R := by rw [c.2.2]; omega
  obtain ⟨K₁c, hK₁c⟩ := hC n hn Tw hN c.1 c.2.1 x (th R / 10) (th R / (100 * (R + 1))) (-(th R / 20))
    (th R / 10 + th R / (100 * (R + 1)) + 1) hrk hθ hθ100 hθσ le_rfl (by linarith) (by linarith) le_rfl
  have hd : 0 < min (min ρ (th R / 100)) 1 := lt_min (lt_min hρ (by positivity)) one_pos
  have hd1 : min (min ρ (th R / 100)) 1 ≤ 1 := min_le_right _ _
  have hdρ : min (min ρ (th R / 100)) 1 ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hdth : min (min ρ (th R / 100)) 1 ≤ th R / 100 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨((R : ℝ) + 1) ^ (c.1 : ℕ) * ((2 * Real.pi) ^ (c.1 : ℕ) * max c0 1 ^ (c.1 : ℕ) *
    (1 / min (min ρ (th R / 100)) 1) ^ ((c.1 : ℕ) * R) * max 0 K₁c), fun i r' hr' c' s hbox hsep => ?_⟩
  have hr'R : r' ≤ R := le_of_lt (lt_of_le_of_lt (Finset.mem_Icc.1 hr').2 hrR)
  have hr'r : r' ≤ r := (Finset.mem_Icc.1 hr').2
  have hk₀ : (c'.1 : ℕ) ≤ R := le_trans (Nat.le_of_lt_succ c'.1.isLt) hr'R
  have hrk' : ∑ b, (base T).rank (c'.2.1 b) ≤ R := by rw [c'.2.2]; exact hr'R
  obtain ⟨hU, heq, hbd⟩ := hK₁c i c'.1 c'.2.1 hrk' s hbox
  have hre_s : ∀ b, th R / 10 - th R / (100 * (R + 1)) ≤ (s b).re ∧ (s b).re ≤ th R / 10 + th R / (100 * (R + 1)) :=
    fun b => ⟨by linarith [(abs_le.1 (hbox b)).1], by linarith [(abs_le.1 (hbox b)).2]⟩
  have hPole : ∀ t : Fin c.1 → ℝ, MatchedPoleProduct c.2.1 c'.2.1 s (line (th R / 10 + th R / (100 * (R + 1)) + 1) t) ≠ 0 := by
    intro t
    unfold MatchedPoleProduct
    refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => ?_
    split_ifs
    · intro h
      have := congrArg Complex.re h
      rw [Complex.sub_re, line_re, Complex.zero_re] at this
      linarith [(hre_s b).2]
    · exact one_ne_zero
  have hInt : ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x c'.2.1 s (line (th R / 10 + th R / (100 * (R + 1)) + 1) t) =
      ∫ t : Fin c.1 → ℝ, PsiE T Tw n gc R i c.2.1 x c'.2.1 s (line (th R / 10 + th R / (100 * (R + 1)) + 1) t) /
        MatchedPoleProduct c.2.1 c'.2.1 s (line (th R / 10 + th R / (100 * (R + 1)) + 1) t) := by
    congr 1
    funext t
    exact eq_div_of_mul_eq (hPole t) (heq t).symm
  have hX1 : 1 ≤ (W0 T Tw n gc).X i := one_le_pow₀ (T_ge_one Tw.toTower i.1)
  have hT0 : 0 ≤ (W0 T Tw n gc).T i ^ C₃c := Real.rpow_nonneg (zero_le_one.trans (T_ge_one Tw.toTower i.1)) _
  have hPw : 0 ≤ (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂c * (th R / 10 + 1 - -(th R / 20))) :=
    Real.rpow_nonneg (by linarith [one_le_prod_conductor_mul T c'.2.1 s]) _
  have hK0 : 0 ≤ max 0 K₁c := le_max_left _ _
  have huμ_none : ∀ (μ : Fin c.1 → Option (Fin c'.1)) (t : {a // μ a = none} → ℝ) (a : Fin c.1) (h : μ a = none),
      uμ μ s (-(th R / 20)) t a = ((-(th R / 20) : ℝ) : ℂ) + t ⟨a, h⟩ * I := fun μ t a h => by simp [uμ, h]
  have huμ_some : ∀ (μ : Fin c.1 → Option (Fin c'.1)) (t : {a // μ a = none} → ℝ) (a : Fin c.1) (b : Fin c'.1)
      (h : μ a = some b), uμ μ s (-(th R / 20)) t a = s b := fun μ t a b h => by simp [uμ, h]
  have hmain := res_core hRE c.1 c'.1 (fun a b => c.2.1 a = c'.2.1 b) s (-(th R / 20))
    (th R / 10 + th R / (100 * (R + 1)) + 1)
    (max 0 K₁c * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂c * (th R / 10 + 1 - -(th R / 20))) *
      (W0 T Tw n gc).T i ^ C₃c *
      (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (th R / 10 + th R / (100 * (R + 1)) + 1)))
    (PsiE T Tw n gc R i c.2.1 x c'.2.1 s)
    (fun j j' h => by
      by_contra hne
      have := hsep j j' hne
      rw [h, sub_self, norm_zero] at this
      linarith)
    (by linarith) (fun b => ⟨by linarith [(hre_s b).1], by linarith [(hre_s b).2]⟩) hU
    (fun u hu => by
      refine (hbd u hu).trans ?_
      have hprod : 0 ≤ ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) :=
        Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
      refine mul_le_mul_of_nonneg_right ?_ hprod
      have hXe : (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (u a).re) ≤
          (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (th R / 10 + th R / (100 * (R + 1)) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hu a).2 (Nat.cast_nonneg _))
      have hXn : 0 ≤ (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (u a).re) :=
        Real.rpow_nonneg (by linarith) _
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hPw) hT0) hXe hXn
        (mul_nonneg (mul_nonneg hK0 hPw) hT0))
    (min (min ρ (th R / 100)) 1)
    (max 0 K₁c * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂c * (th R / 10 + 1 - -(th R / 20))) *
      (W0 T Tw n gc).T i ^ C₃c *
      (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20))
    hd hd1 (by positivity)
    (fun b => by linarith [(hre_s b).1])
    (fun b b' h => hdρ.trans (hsep b b' h))
    (fun μ hE hI t => by
      push Not at hI
      obtain ⟨a, a', haa, hsome, hne⟩ := hI
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
      have hb' : μ a' = some b := haa ▸ hb
      have hπ : c.2.1 a = c.2.1 a' := (hE a b hb).trans (hE a' b hb').symm
      exact continuedIntegrand_eq_zero_of_repeated T Tw n gc R i c.2.1 x c'.2.1 s _ a a' hne hπ
        (by rw [huμ_some μ t a b hb, huμ_some μ t a' b hb']))
    (fun μ hE hI t => by
      have hu : ∀ a, -(th R / 20) ≤ (uμ μ s (-(th R / 20)) t a).re ∧
          (uμ μ s (-(th R / 20)) t a).re ≤ th R / 10 + th R / (100 * (R + 1)) + 1 := by
        intro a
        rcases h : μ a with _ | b
        · rw [huμ_none μ t a h, re_pt]; constructor <;> linarith
        · rw [huμ_some μ t a b h]; constructor <;> linarith [(hre_s b).1, (hre_s b).2]
      have hE' : ∀ a b, μ a = some b → (base T).rank (c.2.1 a) = (base T).rank (c'.2.1 b) :=
        fun a b h => by rw [hE a b h]
      have hMr := matched_rank (fun a => (base T).rank (c.2.1 a)) (fun b => (base T).rank (c'.2.1 b)) μ hE' hI
      rw [c'.2.2] at hMr
      have hexp := exp_sum (fun a => (base T).rank (c.2.1 a)) μ (fun a => (uμ μ s (-(th R / 20)) t a).re)
        (th R / 10 + th R / (100 * (R + 1))) (th R / 20) r r' c.2.2 hMr hr'r (by positivity) (by positivity)
        (fun a h => by rw [huμ_none μ t a h, re_pt])
        (fun a h => by
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
          rw [huμ_some μ t a b hb]; exact (hre_s b).2)
      have hX : (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (uμ μ s (-(th R / 20)) t a).re) ≤
          (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hexp
      have hprod : ∏ a, (1 + |(uμ μ s (-(th R / 20)) t a).im|) ^ (-2 : ℝ) ≤
          ∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun a => μ a = none)
          (fun a => (1 + |(uμ μ s (-(th R / 20)) t a).im|) ^ (-2 : ℝ))]
        have e1 : ∏ a : {a // μ a = none}, (1 + |(uμ μ s (-(th R / 20)) t a).im|) ^ (-2 : ℝ) =
            ∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ) :=
          Finset.prod_congr rfl fun a _ => by rw [huμ_none μ t a.1 a.2, im_pt]
        have e2 : ∏ a : {a // ¬ μ a = none}, (1 + |(uμ μ s (-(th R / 20)) t a).im|) ^ (-2 : ℝ) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg (by positivity) _)
            (fun a _ => Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (uμ μ s (-(th R / 20)) t a).im])
              (by norm_num))
        rw [e1]
        calc (∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ)) *
              ∏ a : {a // ¬ μ a = none}, (1 + |(uμ μ s (-(th R / 20)) t a).im|) ^ (-2 : ℝ)
            ≤ (∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left e2 (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
          _ = _ := mul_one _
      have hp0 : 0 ≤ ∏ a, (1 + |(uμ μ s (-(th R / 20)) t a).im|) ^ (-2 : ℝ) :=
        Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
      have hXn : 0 ≤ (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (uμ μ s (-(th R / 20)) t a).re) :=
        Real.rpow_nonneg (by linarith) _
      have hXe : 0 ≤ (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20) :=
        Real.rpow_nonneg (by linarith) _
      refine (hbd _ hu).trans ?_
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hPw) hT0)
        hX hXn (mul_nonneg (mul_nonneg hK0 hPw) hT0)) hprod hp0
        (mul_nonneg (mul_nonneg (mul_nonneg hK0 hPw) hT0) hXe))
  have hCompanionIntegrable : ∫ t : Fin c.1 → ℝ, PsiE T Tw n gc R i c.2.1 x c'.2.1 s (line (th R / 10 + th R / (100 * (R + 1)) + 1) t) /
        MatchedPoleProduct c.2.1 c'.2.1 s (line (th R / 10 + th R / (100 * (R + 1)) + 1) t) =
      ∫ t : Fin c.1 → ℝ, PsiE T Tw n gc R i c.2.1 x c'.2.1 s
          (fun a => ((th R / 10 + th R / (100 * (R + 1)) + 1 : ℝ) : ℂ) + t a * I) /
        ∏ a, ∏ b, (if c.2.1 a = c'.2.1 b then ((th R / 10 + th R / (100 * (R + 1)) + 1 : ℝ) : ℂ) + t a * I - s b
          else 1) := by
    congr 1
    funext t
    unfold MatchedPoleProduct line
    congr 1
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    congr 1
  rw [norm_mul, hInt, hCompanionIntegrable]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv2pi_le _)).trans (hmain.trans ?_)
  have hXe : 0 ≤ (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20) :=
    Real.rpow_nonneg (by linarith) _
  have hZ := mul_nonneg (mul_nonneg hPw hT0) hXe
  have h1d : 1 ≤ 1 / min (min ρ (th R / 100)) 1 := by rw [le_div_iff₀ hd]; linarith
  have hpow1 : (1 / min (min ρ (th R / 100)) 1) ^ ((c.1 : ℕ) * (c'.1 : ℕ)) ≤
      (1 / min (min ρ (th R / 100)) 1) ^ ((c.1 : ℕ) * R) :=
    pow_le_pow_right₀ h1d (Nat.mul_le_mul_left _ hk₀)
  have hpow2 : (((c'.1 : ℕ) + 1) ^ (c.1 : ℕ) : ℕ) ≤ ((R : ℝ) + 1) ^ (c.1 : ℕ) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk₀) _
  have hA1 : 0 ≤ (2 * Real.pi) ^ (c.1 : ℕ) * max c0 1 ^ (c.1 : ℕ) := by positivity
  calc ((((c'.1 : ℕ) + 1) ^ (c.1 : ℕ) : ℕ) : ℝ) * ((2 * Real.pi) ^ (c.1 : ℕ) * max c0 1 ^ (c.1 : ℕ) *
        (1 / min (min ρ (th R / 100)) 1) ^ ((c.1 : ℕ) * (c'.1 : ℕ)) *
        (max 0 K₁c * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂c * (th R / 10 + 1 - -(th R / 20))) *
          (W0 T Tw n gc).T i ^ C₃c *
          (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20)))
      = ((((c'.1 : ℕ) + 1) ^ (c.1 : ℕ) : ℕ) : ℝ) * (((2 * Real.pi) ^ (c.1 : ℕ) * max c0 1 ^ (c.1 : ℕ)) *
        (1 / min (min ρ (th R / 100)) 1) ^ ((c.1 : ℕ) * (c'.1 : ℕ)) * max 0 K₁c) *
        ((∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂c * (th R / 10 + 1 - -(th R / 20))) *
          (W0 T Tw n gc).T i ^ C₃c *
          (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20)) := by ring
    _ ≤ ((R : ℝ) + 1) ^ (c.1 : ℕ) * (((2 * Real.pi) ^ (c.1 : ℕ) * max c0 1 ^ (c.1 : ℕ)) *
        (1 / min (min ρ (th R / 100)) 1) ^ ((c.1 : ℕ) * R) * max 0 K₁c) *
        ((∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂c * (th R / 10 + 1 - -(th R / 20))) *
          (W0 T Tw n gc).T i ^ C₃c *
          (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hpow2 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow1 hA1) hK0) (by positivity) (by positivity)) hZ
    _ = _ := by ring


end ArtinGaloisProofs.LowRankBound
