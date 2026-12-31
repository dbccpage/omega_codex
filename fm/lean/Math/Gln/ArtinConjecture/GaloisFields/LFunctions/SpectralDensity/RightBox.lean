import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.LeftBoxEulerProduct
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {m : ℕ} {B : Base} (W : TowerWithFamilies B) (π : Fin m → B.Form)

theorem openStrip (lo hi : ℝ) : IsOpen {v : Fin m → ℂ | ∀ a, lo < (v a).re ∧ (v a).re < hi} := by
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun a => ?_
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply a))).inter
    (isOpen_lt (Complex.continuous_re.comp (continuous_apply a)) continuous_const)

theorem one_add_norm_sub (z w : ℂ) : 1 + ‖-z - w‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by
  have : ‖-z - w‖ ≤ ‖z‖ + ‖w‖ := by
    rw [show -z - w = -(z + w) by ring, norm_neg]; exact norm_add_le _ _
  nlinarith [norm_nonneg z, norm_nonneg w, mul_nonneg (norm_nonneg z) (norm_nonneg w)]

theorem box_F0 (hDE : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b)))
    (g : Fin m → ℂ → ℂ) (M M' : ℝ) (hM : -1 ≤ M) (hMM' : M < M')
    (hgd : ∀ a, DifferentiableOn ℂ (g a) {u | -2 < u.re ∧ u.re < M'})
    (Cg Ng : ℝ) (hNg : 0 ≤ Ng) (hgb : ∀ a u, -1 ≤ u.re → u.re ≤ M → ‖g a u‖ ≤ Cg * (1 + ‖u‖) ^ Ng)
    (CD ND : ℝ) (hND : 0 ≤ ND)
    (hDb : ∀ a b z, -2 * M ≤ z.re → z.re ≤ 2 → ‖DEz W (B.star (π a)) (π b) z‖ ≤ CD * (1 + ‖z‖) ^ ND) :
    Box (fun v => exp (∑ a, v a ^ 2) * F1 W π g v) (fun _ => -1) (fun _ => M) := by
  set Q : (Fin m → ℂ) → ℂ := fun v => exp (∑ a, v a ^ 2) * F1 W π g v with hQ
  have hU : ∀ v : Fin m → ℂ, (∀ a, -2 < (v a).re ∧ (v a).re < M') → DifferentiableAt ℂ Q v := by
    intro v hv
    refine DifferentiableAt.mul ?_ ?_
    · exact (DifferentiableAt.fun_sum fun a _ => (differentiableAt_apply a v).pow 2).cexp
    unfold F1
    refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul (differentiableAt_const _) ?_) ?_) (diff_dif π v)
    · refine diffAt_prod _ _ v fun a _ => diff_coord a (h := g a) ?_
      refine (hgd a).differentiableAt (IsOpen.mem_nhds ?_ (hv a))
      exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    · refine differentiableAt_pairProduct fun a b _ => ?_
      have hlin : DifferentiableAt ℂ (fun w : Fin m → ℂ => -w a - w b) v :=
        (differentiableAt_apply a v).neg.sub (differentiableAt_apply b v)
      have hD := (hDE a b).1.differentiableAt.comp v hlin
      unfold RegularisedPairFactor; split
      · exact hD.neg
      · exact ((differentiableAt_apply a v).add (differentiableAt_apply b v)).mul hD
  have hPB : PolynomiallyBoundedOnBox (fun _ => -1) (fun _ => M) (F1 W π g) := by
    have hprod : PolynomiallyBoundedOnBox (fun _ => -1) (fun _ => M) fun v => ∏ a, g a (v a) :=
      PolynomiallyBoundedOnBox.prod _ _ fun a _ => PolynomiallyBoundedOnBox.coord a (g a) Cg Ng hNg fun σ hσ s =>
        hgb a _ (by rw [re_verticalLine]; exact hσ.1 a) (by rw [re_verticalLine]; exact hσ.2 a)
    have hpp : PolynomiallyBoundedOnBox (fun _ => -1) (fun _ => M) fun v => pp fun a b => RegularisedPairFactor W π a b v := by
      refine PolynomiallyBoundedOnBox.auxProperty _ fun a b _ => ?_
      refine PolynomiallyBoundedOnBox.pair a b (fun z w => if B.star (π a) = π b then -DEz W (B.star (π a)) (π b) (-z - w)
        else (z + w) * DEz W (B.star (π a)) (π b) (-z - w)) CD (ND + 1) (by linarith) fun σ hσ s => ?_
      set z := ln σ s a
      set w := ln σ s b
      have h1 : -2 * M ≤ (-z - w).re := by
        simp only [Complex.sub_re, Complex.neg_re, z, w, re_verticalLine]; linarith [hσ.2 a, hσ.2 b]
      have h2 : (-z - w).re ≤ 2 := by
        simp only [Complex.sub_re, Complex.neg_re, z, w, re_verticalLine]; linarith [hσ.1 a, hσ.1 b]
      have hb := hDb a b (-z - w) h1 h2
      have hX : 1 ≤ (1 + ‖z‖) * (1 + ‖w‖) := by nlinarith [norm_nonneg z, norm_nonneg w]
      have hC0 : 0 ≤ CD := by
        have : 0 < (1 + ‖-z - w‖) ^ ND := Real.rpow_pos_of_pos (by positivity) _
        nlinarith [norm_nonneg (DEz W (B.star (π a)) (π b) (-z - w))]
      have hb' : ‖DEz W (B.star (π a)) (π b) (-z - w)‖ ≤ CD * ((1 + ‖z‖) * (1 + ‖w‖)) ^ ND :=
        le_trans hb (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (one_add_norm_sub z w) hND) hC0)
      have hpow : ((1 + ‖z‖) * (1 + ‖w‖)) ^ (ND + 1) = ((1 + ‖z‖) * (1 + ‖w‖)) ^ ND * ((1 + ‖z‖) * (1 + ‖w‖)) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      have hP0 : 0 ≤ ((1 + ‖z‖) * (1 + ‖w‖)) ^ ND := by positivity
      show ‖(if B.star (π a) = π b then -DEz W (B.star (π a)) (π b) (-z - w)
        else (z + w) * DEz W (B.star (π a)) (π b) (-z - w))‖ ≤ _
      rw [hpow]
      split
      · rw [norm_neg]
        calc _ ≤ CD * ((1 + ‖z‖) * (1 + ‖w‖)) ^ ND := hb'
          _ ≤ CD * (((1 + ‖z‖) * (1 + ‖w‖)) ^ ND * ((1 + ‖z‖) * (1 + ‖w‖))) := by
            apply mul_le_mul_of_nonneg_left _ hC0; nlinarith
      · rw [norm_mul]
        calc ‖z + w‖ * ‖DEz W (B.star (π a)) (π b) (-z - w)‖ ≤ ((1 + ‖z‖) * (1 + ‖w‖)) * (CD * ((1 + ‖z‖) * (1 + ‖w‖)) ^ ND) :=
              mul_le_mul (le_trans (norm_add_le _ _) (le_pair _ _)) hb' (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have := (((PolynomiallyBoundedOnBox.const (2 ^ m : ℂ)).mul hprod).mul hpp).mul (PolynomiallyBoundedOnBox.dif (lo := fun _ => (-1 : ℝ)) (hi := fun _ => M) π)
    exact this
  obtain ⟨CB, hCB⟩ := hPB.gauss
  refine ⟨fun σ hσ _ => ?_, fun q hq k _ => ?_, ⟨CB, hCB⟩⟩
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun s => ?_)
    refine (hU _ fun a => ⟨?_, ?_⟩).continuousAt.comp (continuous_verticalLine₃ σ).continuousAt
    · rw [re_verticalLine]; linarith [hσ.1 a]
    · rw [re_verticalLine]; linarith [hσ.2 a]
  · have hq' : ∀ a, -1 ≤ (q a).re ∧ (q a).re ≤ M := fun a => ⟨hq.1 a, hq.2 a⟩
    exact differentiableAt_update (hU q fun a => ⟨by linarith [(hq' a).1], by linarith [(hq' a).2]⟩) k

theorem productWeight_le_one (s : Fin m → ℝ) : wP s ≤ 1 := by
  unfold wP
  refine Finset.prod_le_one₀ (fun a _ => w1_nonneg _) fun a _ => ?_
  unfold w1
  rw [inv_le_one₀ (by positivity)]; nlinarith [sq_nonneg (s a)]

theorem ln_const_sub_ln_const (M : ℝ) (t : Fin m → ℝ) (a b : Fin m) :
    ln (fun _ => M) t a - ln (fun _ => M) t b = ((t a - t b : ℝ) : ℂ) * I := by
  simp [ln]; ring

theorem abs_im_le (σ s : Fin m → ℝ) (a : Fin m) : |s a| ≤ ‖ln σ s a‖ := by
  have : (ln σ s a).im = s a := by simp [ln]
  rw [← this]; exact Complex.abs_im_le_norm _

set_option maxHeartbeats 800000 in
theorem H0_props (hB : B.toPlaces.HasBoundedNormMultiplicity) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hd : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (hDE3 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (π b) (DEz W (π a) (π b))) (M : ℝ) (hM : 1 ≤ M)
    (hRes : ∀ a, (W.Res (π a) : ℂ) ≠ 0) (hnz : ∀ a b, a ≠ b → ∀ s : ℝ, DEz W (π a) (π b) (s * I) ≠ 0)
    (C3 N3 : ℝ) (hN3 : 0 ≤ N3) (hDb3 : ∀ a b (s : ℝ), ‖DEz W (π a) (π b) (s * I)‖ ≤ C3 * (1 + |s|) ^ N3) :
    Continuous (fun t => H0 W π (ln (fun _ => M) t)) ∧ (∀ t, H0 W π (ln (fun _ => M) t) ≠ 0) ∧
      ∃ C, ∀ t, ‖H0 W π (ln (fun _ => M) t)‖ ≤ C := by
  have hdK : ∀ a p, ‖W.dat (π a) p‖ ≤ K := fun a p => le_trans (hd a p) (by
    have := rpow_neg_le_one hB p (y := θ) hθ.le; nlinarith)
  have hre : ∀ (t : Fin m → ℝ) (a : Fin m), (ln (fun _ => M) t a).re = M := fun t a => re_verticalLine _ t a
  have hcoord : ∀ a : Fin m, Continuous fun t : Fin m → ℝ => ln (fun _ => M) t a := fun a => by
    unfold ln; fun_prop
  have hsh : ∀ (t : Fin m → ℝ) (a : Fin m), (Summable fun p => ‖sh (W.dat (π a)) (ln (fun _ => M) t a) p‖) ∧
      (∀ p, ‖sh (W.dat (π a)) (ln (fun _ => M) t a) p‖ ≤ K) ∧
      ∑' p, ‖sh (W.dat (π a)) (ln (fun _ => M) t a) p‖ ≤ S0 (B := B) K θ :=
    fun t a => tsum_sh_le hB hK hθ (hd a) (by rw [hre]; linarith)
  have hden : ∀ t : Fin m → ℝ, Apm (-1) (∑ a, sh (W.dat (π a)) (ln (fun _ => M) t a)) =
      (∏ a, Apm (-1) (sh (W.dat (π a)) (ln (fun _ => M) t a))) *
        pp fun a b => exp (pr (sh (W.dat (π a)) (ln (fun _ => M) t a + ln (fun _ => M) t b)) (W.dat (π b))) := by
    intro t
    rw [asaiProduct_sum hB (-1) _ K (fun a => (hsh t a).1) (fun a => (hsh t a).2.1)]
    congr 1
    unfold pp
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    rw [pairing_shift_shift_eq_add hB]
  have hcA : ∀ a, Continuous fun t : Fin m → ℝ => Apm (-1) (sh (W.dat (π a)) (ln (fun _ => M) t a)) := by
    intro a
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 := differentiableAt_asaiProduct_shift hB (-1) hK hθ (hd a) (z₀ := ln (fun _ => M) t a) (by rw [hre]; linarith)
    exact ContinuousAt.comp (g := fun z => Apm (-1) (sh (W.dat (π a)) z)) (f := fun t => ln (fun _ => M) t a)
      h1.continuousAt (hcoord a).continuousAt
  have hcE : ∀ a b, Continuous fun t : Fin m → ℝ =>
      exp (pr (sh (W.dat (π a)) (ln (fun _ => M) t a + ln (fun _ => M) t b)) (W.dat (π b))) := by
    intro a b
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 := differentiableAt_pr_sh hB hK hθ (hd a) (hdK b) (z₀ := ln (fun _ => M) t a + ln (fun _ => M) t b)
      (by simp only [Complex.add_re, hre]; linarith)
    refine (Complex.continuous_exp.continuousAt).comp ?_
    exact ContinuousAt.comp (g := fun z => pr (sh (W.dat (π a)) z) (W.dat (π b)))
      (f := fun t => ln (fun _ => M) t a + ln (fun _ => M) t b) h1.continuousAt ((hcoord a).add (hcoord b)).continuousAt
  have hcD : ∀ a b, Continuous fun t : Fin m → ℝ => DEz W (π a) (π b) (ln (fun _ => M) t a - ln (fun _ => M) t b) :=
    fun a b => Continuous.comp (g := DEz W (π a) (π b)) (f := fun t => ln (fun _ => M) t a - ln (fun _ => M) t b)
      (hDE3 a b).1.continuous ((hcoord a).sub (hcoord b))
  have hg0 : Continuous fun t : Fin m → ℝ => g0 0 (ln (fun _ => M) t) := by
    have e : (fun t : Fin m → ℝ => g0 0 (ln (fun _ => M) t)) = fun t => exp (∑ a, (0 : Fin m → ℂ) a * ln (fun _ => M) t a) *
        (2 ^ m * (∏ a, ln (fun _ => M) t a) * (∏ a, ∏ b, if a < b then ln (fun _ => M) t a + ln (fun _ => M) t b else 1) *
          exp (∑ a, ln (fun _ => M) t a ^ 2)) := funext fun t => g0_split _ _
    rw [e]
    refine Continuous.mul (Complex.continuous_exp.comp (continuous_finsetSum _ fun a _ => continuous_const.mul (hcoord a))) ?_
    refine Continuous.mul (Continuous.mul (continuous_const.mul (continuous_finsetProd _ fun a _ => hcoord a)) ?_) ?_
    · refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
      split
      · exact (hcoord a).add (hcoord b)
      · exact continuous_const
    · exact Complex.continuous_exp.comp (continuous_finsetSum _ fun a _ => (hcoord a).pow 2)
  have hAne : ∀ t : Fin m → ℝ, (∏ a, Apm (-1) (sh (W.dat (π a)) (ln (fun _ => M) t a))) *
      (pp fun a b => exp (pr (sh (W.dat (π a)) (ln (fun _ => M) t a + ln (fun _ => M) t b)) (W.dat (π b)))) ≠ 0 :=
    fun t => mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => Complex.exp_ne_zero _)
      (pairProduct_ne_zero _ fun a b _ => Complex.exp_ne_zero _)
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun t => H0 W π (ln (fun _ => M) t)) = fun t => g0 0 (ln (fun _ => M) t) * (∏ a, (W.Res (π a) : ℂ)) *
        (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (ln (fun _ => M) t a - ln (fun _ => M) t b) else 1) /
        ((∏ a, Apm (-1) (sh (W.dat (π a)) (ln (fun _ => M) t a))) *
          pp fun a b => exp (pr (sh (W.dat (π a)) (ln (fun _ => M) t a + ln (fun _ => M) t b)) (W.dat (π b)))) := by
      funext t; unfold H0; rw [hden t]
    rw [e]
    refine Continuous.div ((hg0.mul continuous_const).mul ?_) ((continuous_finsetProd _ fun a _ => hcA a).mul ?_) hAne
    · refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
      split
      · exact hcD a b
      · exact continuous_const
    · unfold pp
      refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
      split
      · exact hcE a b
      · exact continuous_const
  · intro t
    unfold H0
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (Complex.exp_ne_zero _)
    · rw [g0_split]
      have hu0 : ∀ a, ln (fun _ => M) t a ≠ 0 := fun a h0 => by
        have := hre t a; rw [h0] at this; simp at this; linarith
      refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)) ?_) (Complex.exp_ne_zero _))
      refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => ?_
      split
      · intro h0; have := congrArg Complex.re h0; simp only [Complex.add_re, hre, Complex.zero_re] at this; linarith
      · exact one_ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun a _ => hRes a
    · refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => ?_
      split
      · rw [ln_const_sub_ln_const]; exact hnz a b ‹_› _
      · exact one_ne_zero
  ·
    set X : (Fin m → ℂ) → ℂ := fun v => 2 ^ m * (∏ a, v a) * (pp fun a b => v a + v b) * (∏ a, (W.Res (π a) : ℂ)) *
      (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (v a - v b) else 1) *
      (Apm (-1) (∑ a, sh (W.dat (π a)) (v a)))⁻¹ with hX
    have hHX : ∀ t : Fin m → ℝ, H0 W π (ln (fun _ => M) t) = exp (∑ a, (ln (fun _ => M) t a) ^ 2) * X (ln (fun _ => M) t) := by
      intro t; unfold H0; rw [g0_split]; simp only [hX, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        Complex.exp_zero, one_mul, pp]; field_simp
    set lo : Fin m → ℝ := fun _ => M
    have hbox : ∀ σ ∈ Icc lo lo, σ = lo := fun σ hσ => le_antisymm hσ.2 hσ.1
    have hPX : PolynomiallyBoundedOnBox lo lo X := by
      have h1 : PolynomiallyBoundedOnBox lo lo fun v => ∏ a, v a := PolynomiallyBoundedOnBox.prod _ _ fun a _ => PolynomiallyBoundedOnBox.coord_id a
      have h2 : PolynomiallyBoundedOnBox lo lo fun v => pp fun a b => v a + v b := PolynomiallyBoundedOnBox.auxProperty _ fun a b _ =>
        PolynomiallyBoundedOnBox.pair a b (fun z w => z + w) 1 1 (by norm_num) fun σ _ s => by
          rw [Real.rpow_one, one_mul]; exact le_trans (norm_add_le _ _) (le_pair _ _)
      have h3 : PolynomiallyBoundedOnBox lo lo fun v => ∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (v a - v b) else 1 := by
        refine PolynomiallyBoundedOnBox.prod _ _ fun a _ => PolynomiallyBoundedOnBox.prod _ _ fun b _ => PolynomiallyBoundedOnBox.ite _ _ fun _ => ?_
        refine PolynomiallyBoundedOnBox.pair a b (fun z w => DEz W (π a) (π b) (z - w)) C3 N3 hN3 fun σ hσ s => ?_
        rw [hbox σ hσ]
        show ‖DEz W (π a) (π b) (ln (fun _ => M) s a - ln (fun _ => M) s b)‖ ≤ _
        rw [ln_const_sub_ln_const]
        refine le_trans (hDb3 a b _) ?_
        have hC0 : 0 ≤ C3 := by
          have : 0 < (1 + |s a - s b|) ^ N3 := Real.rpow_pos_of_pos (by positivity) _
          nlinarith [norm_nonneg (DEz W (π a) (π b) (((s a - s b : ℝ) : ℂ) * I)), hDb3 a b (s a - s b)]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hN3) hC0
        have := abs_im_le lo s a
        have := abs_im_le lo s b
        have := abs_sub (s a) (s b)
        nlinarith [norm_nonneg (ln lo s a), norm_nonneg (ln lo s b), mul_nonneg (norm_nonneg (ln lo s a)) (norm_nonneg (ln lo s b))]
      have h4 : PolynomiallyBoundedOnBox lo lo fun v => (Apm (-1) (∑ a, sh (W.dat (π a)) (v a)))⁻¹ := by
        refine PolynomiallyBoundedOnBox.bdd _ (Real.exp (m * S0 (B := B) K θ + (m * K) * (m * S0 (B := B) K θ))) fun σ hσ s => ?_
        rw [hbox σ hσ]
        have hs1 : Summable fun p => ∑ a, ‖sh (W.dat (π a)) (ln lo s a) p‖ := summable_sum fun a _ => (hsh s a).1
        have hle : ∀ p, ‖(∑ a, sh (W.dat (π a)) (ln lo s a)) p‖ ≤ ∑ a, ‖sh (W.dat (π a)) (ln lo s a) p‖ := fun p => by
          rw [Finset.sum_apply]; exact norm_sum_le _ _
        have hs2 : Summable fun p => ‖(∑ a, sh (W.dat (π a)) (ln lo s a)) p‖ :=
          Summable.of_nonneg_of_le (fun p => norm_nonneg _) hle hs1
        have hb : ∀ p, ‖(∑ a, sh (W.dat (π a)) (ln lo s a)) p‖ ≤ m * K := fun p => by
          refine le_trans (hle p) (le_trans (Finset.sum_le_sum fun a _ => (hsh s a).2.1 p) ?_)
          simp
        have ht : ∑' p, ‖(∑ a, sh (W.dat (π a)) (ln lo s a)) p‖ ≤ m * S0 (B := B) K θ := by
          refine le_trans (hs2.tsum_le_tsum hle hs1) ?_
          rw [Summable.tsum_finsetSum fun a _ => (hsh s a).1]
          refine le_trans (Finset.sum_le_sum fun a _ => (hsh s a).2.2) ?_
          simp
        refine le_trans (norm_inv_asaiProduct_le_exp_tsum hB (-1) _ (m * K) hs2 hb) (Real.exp_le_exp.2 ?_)
        have h0 : 0 ≤ ∑' p, ‖(∑ a, sh (W.dat (π a)) (ln lo s a)) p‖ := tsum_nonneg fun p => norm_nonneg _
        have hmK : 0 ≤ (m : ℝ) * K := by positivity
        nlinarith
      have := ((((((PolynomiallyBoundedOnBox.const (2 ^ m : ℂ)).mul h1).mul h2).mul (PolynomiallyBoundedOnBox.const (∏ a, (W.Res (π a) : ℂ)))).mul h3).mul h4)
      exact this
    obtain ⟨C, hC⟩ := hPX.gauss
    refine ⟨|C|, fun t => ?_⟩
    rw [hHX t]
    refine le_trans (hC lo ⟨le_refl _, le_refl _⟩ t) ?_
    rcases le_total 0 C with h | h
    · rw [abs_of_nonneg h]; exact le_trans (mul_le_mul_of_nonneg_left (productWeight_le_one t) h) (by rw [mul_one])
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h (productWeight_nonneg t)) (abs_nonneg _)

end ArtinGaloisProofs.a12_s4
