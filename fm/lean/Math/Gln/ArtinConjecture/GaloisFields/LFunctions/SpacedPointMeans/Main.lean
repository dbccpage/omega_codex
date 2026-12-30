import Gln.ArtinConjecture.GaloisFields.LFunctions.SpacedPointMeans.FamilyMajorant
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpacedPointMeans.PairSums
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PairingTailMeanProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option maxHeartbeats 800000 in
theorem main {B : Base} {c : Consts} (hG : ArtinGalois.A9.Gallagher) (hS : ArtinGalois.A9.Spaced) (hSS : ArtinGalois.A9.ShortSum)
    (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y) (n₀ : ℕ) (r : ℕ) (e₃ : ℝ) (he2 : 2 ≤ e₃) (W : TowerWithFamilies B) (hW : W.Ax c)
    (he : 3 * ((((hh B n₀ + 1) * (4 * (hh B n₀ + 1)) : ℕ) : ℝ) * (2 * c.C + 2)) + 2 ≤ c.ϑ * e₃) :
    W.EventuallyUpToEpsilonPower fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j → ∀ (θ : ℝ) (J : Finset ℤ) (s s' : LineParameters _),
      (∀ t ∈ J, W.T i / 2 ≤ t + θ ∧ t + θ ≤ 3 * W.T i) →
      ∑ t ∈ J, ∑ t' ∈ J, ‖PairingTail W i ψ e₃ (σ W + (t + θ : ℝ) * I) (σ W + (t' + θ : ℝ) * I) s s'‖ ≤ K * W.T i ^ (3 / 2 : ℝ) := by
  intro ε hε
  have hϑ1 : c.ϑ ≤ 1 := by
    have hC : 1 ≤ c.C := hW.A1.2.2.1
    clear he
    simp only [Consts.ϑ]
    exact (div_le_one (by positivity)).2 (by nlinarith)
  set h := hh B n₀ with hhd
  set k : ℕ := 4 * (h + 1) with hk
  set Cc : ℝ := (((h + 1) * k : ℕ) : ℝ) * (2 * c.C + 2) with hCc
  have hC : 1 ≤ c.C := hW.A1.2.2.1
  have hA : B.toPlaces.HasBoundedNormMultiplicity := hW.pl
  have hϑ : 0 < c.ϑ := by simp only [Consts.ϑ]; positivity
  have hCc0 : 0 ≤ Cc := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨r', hfam⟩ := exists_family_majorant hW h k
  obtain ⟨K, hK, hmaj⟩ := hfam (ε / 8) (by positivity)
  obtain ⟨KB, hKB, hser⟩ := series_mean hG hS hSS c.ϑ Cc r' hϑ hϑ1 hCc0
  set δ : ℝ := ε / (2 * ((4 * r' + 2 : ℕ) : ℝ)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set KL : ℝ := (1 / δ) ^ (4 * r' + 2) with hKL
  refine ⟨36 * Real.sqrt KB * K ^ 4 * KL + 1, Real.exp (2 / c.ϑ + 1), by positivity, ?_⟩
  intro i hi vdm ψ η j hadm θ J s s' hJ
  have hT2 : 2 ≤ W.T i := hW.T1 i
  set T := W.T i with hTd
  set L := Real.log T with hLd
  have hLge : 2 / c.ϑ + 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hi
    rwa [Real.log_exp] at this
  have hL : 1 ≤ L := by linarith [show 0 < 2 / c.ϑ by positivity]
  have hι : 2 * W.ι i = 2 / L := by rw [hLd, hTd, TowerWithFamilies.ι, TowerWithFamilies.𝓛]; ring
  have hι0 : 0 ≤ W.ι i := by linarith [show (0:ℝ) < 2 / L by positivity]
  have hψ : ∀ a π, ψ a = some π → B.rank π ≤ c.R ∧ B.cond π ≤ T := by
    intro a π hπ
    have hm : ψ a ∈ Y ∧ cd B (ψ a) ≤ T := by
      obtain ⟨-, -, -, hψη⟩ := hadm
      exact ⟨(hψη a).1, (hψη a).2.1⟩
    rw [hπ] at hm
    rcases hY with rfl | rfl
    · obtain ⟨π', h1, h2⟩ := hm.1
      cases h1
      exact ⟨h2, hm.2⟩
    · simp [Yφ] at hm
  obtain ⟨e, G, hM, hGa, hexp, hQ, hκ⟩ := hmaj i hL (by linarith) ψ hψ
  set cc : B.P → ℝ := fun p => (k : ℝ) * (‖W.φ p‖ ^ 2 + ∑ a, cl W (ψ a) (bar p)) with hcc
  set κ : ℝ := K * T ^ (ε / 8) with hκd
  have hκ0 : 0 ≤ κ := by positivity
  set Yc : ℝ := T ^ e₃ with hYc
  have hYc0 : 0 < Yc := by positivity
  have hlogY : Real.log Yc = e₃ * L := Real.log_rpow (by linarith) _
  set x : ℝ := 2 / L with hx
  have hx0 : 0 < x := by positivity
  set Φ : ℝ := κ * L ^ r' with hΦ
  have hΦb : ∀ l : B.P → ℂ, (∀ p, ‖l p‖ ≤ cc p * (nm p : ℝ) ^ (-x)) →
      (Summable fun p => ‖l p‖) ∧ Real.exp (∑' p, ‖l p‖) ≤ Φ := by
    intro l hl
    have hs : Summable fun p => ‖l p‖ := (hM.cs x hx0).of_nonneg_of_le (fun _ => norm_nonneg _) hl
    refine ⟨hs, ?_⟩
    have h1 : exp (expo cc e (x : ℂ)) = G x / (x : ℂ) ^ r' := hexp (x : ℂ) (by simpa using hx0)
    have h2 : expo cc e (x : ℂ) = (((∑' p, cc p * (nm p : ℝ) ^ (-x)) + ∑' n : ℕ, e n * ((n + 2 : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) := by
      simp only [expo, Complex.ofReal_add, Complex.ofReal_tsum, Complex.ofReal_mul,
        Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]
    have h3 := congrArg norm h1
    rw [h2, Complex.norm_exp, Complex.ofReal_re, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le] at h3
    have h4 : Real.exp (∑' p, ‖l p‖) ≤ ‖G x‖ / x ^ r' := by
      rw [← h3]
      refine Real.exp_le_exp.2 ((hs.tsum_le_tsum hl (hM.cs x hx0)).trans (le_add_of_nonneg_right ?_))
      exact tsum_nonneg fun n => mul_nonneg (hM.e0 n) (by positivity)
    refine h4.trans ?_
    rw [div_le_iff₀ (by positivity), hΦ, mul_assoc, ← mul_pow, show L * x = 2 by rw [hx]; field_simp]
    exact (hκ _ (by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le])).trans
      (le_mul_of_one_le_right hκ0 (one_le_pow₀ (by norm_num)))
  set S₀ : ℝ := 3 * Real.sqrt T * (Real.sqrt KB * κ * L ^ (r' + 2)) with hS₀
  have hwin : ∀ l : B.P → ℂ, (∀ p, ‖l p‖ ≤ cc p * (nm p : ℝ) ^ (-x)) → ∀ (θ₀ : ℝ) (k₀ : ℤ),
      ∑ q ∈ Finset.Icc k₀ (k₀ + ⌈7 * T⌉₊), ‖tail (sh l ((((q : ℝ) + θ₀ : ℝ) : ℂ) * I)) Yc‖ ≤ S₀ := by
    intro l hl θ₀ k₀
    set a : ℕ+ → ℂ := fun m => tailCutoffWeight Yc m * cf hA.1 l m with had
    have hf : ∀ τ : ℝ, tail (sh l ((τ : ℂ) * I)) Yc = ser a τ := by
      intro τ
      have hls : Summable fun p => ‖sh l ((τ : ℂ) * I) p‖ := by
        refine (hΦb l hl).1.congr fun p => ?_
        rw [sh, norm_mul, norm_npow _ (placeNorm_pos_of_two_le hA.1 p)]
        simp
      rw [ser, ← (hasSum_tail hA hls hYc0).tsum_eq]
      exact tsum_congr fun m => by rw [cf_sh_eq_mul_cpow, had]; ring
    have hsmall : K * T ^ ((((h + 1) * k : ℕ) : ℝ) * (2 * (c.C + 1))) * T ^ (Cc + 1) * Real.exp (-c.ϑ * Real.log Yc) ≤ κ / T := by
      have e1 : Real.exp (-c.ϑ * Real.log Yc) = T ^ (-c.ϑ * e₃) := by
        rw [Real.rpow_def_of_pos (by linarith), hlogY, ← hLd]; ring_nf
      rw [e1, mul_assoc K, mul_assoc K, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), hκd, mul_div_assoc,
        ← Real.rpow_sub_one (by linarith)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by linarith)
      rw [show (((h + 1) * k : ℕ) : ℝ) * (2 * (c.C + 1)) = Cc by rw [hCc]; ring]
      linarith
    have hsq : ∑ q ∈ Finset.Icc k₀ (k₀ + ⌈7 * T⌉₊), ‖ser a ((q : ℝ) + θ₀)‖ ^ 2 ≤ KB * κ ^ 2 * L ^ (2 * r' + 3) := by
      refine hser (dd hA.1 cc e) G κ (K * T ^ ((((h + 1) * k : ℕ) : ℝ) * (2 * (c.C + 1)))) T L Yc (majorantCoeff_nonneg hA.1 cc e)
        (by linarith) hL (by linarith) (by rw [hlogY]; exact mul_le_mul_of_nonneg_right he2 (by linarith)) hGa
        (fun z hz => hexp z hz ▸ hasSum_majorantCoeff_exp hA.1 hM hz) hQ
        (fun z hz => hκ z (hz.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith)))) (by positivity) hsmall a (fun m => ?_) (fun m hm => ?_) θ₀ k₀
      · rw [had, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cutoffWeight_le_one _ _)).trans (norm_coeff_le_majorantCoeff_mul_rpow hA.1 hM hx0 hl m)
      · exact Real.log_le_log hYc0 (lt_of_wY_ne_zero hYc0 (left_ne_zero_of_mul hm)).le
    simp only [hf]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc k₀ (k₀ + ⌈7 * T⌉₊)) (f := fun q : ℤ => ‖ser a ((q : ℝ) + θ₀)‖)
    have hcard : ((Finset.Icc k₀ (k₀ + ⌈7 * T⌉₊)).card : ℝ) ≤ 9 * T := by
      rw [Int.card_Icc, show k₀ + (⌈7 * T⌉₊ : ℤ) + 1 - k₀ = ((⌈7 * T⌉₊ + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 7 * T by linarith)]
    refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    refine hcs.trans ((mul_le_mul hcard hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)).trans ?_)
    rw [hS₀, show (3 * Real.sqrt T * (Real.sqrt KB * κ * L ^ (r' + 2))) ^ 2 =
      9 * Real.sqrt T ^ 2 * (Real.sqrt KB ^ 2 * κ ^ 2 * (L ^ (r' + 2)) ^ 2) by ring,
      Real.sq_sqrt hKB, Real.sq_sqrt (by linarith), ← pow_mul]
    calc 9 * T * (KB * κ ^ 2 * L ^ (2 * r' + 3)) ≤ 9 * T * (KB * κ ^ 2 * L ^ ((r' + 2) * 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)) (by linarith)
      _ = _ := by ring
  set a0 := Θφ W i (σ W : ℂ) s with ha0
  set a0' := Θφ W i (σ W : ℂ) s' with ha0'
  set b0 := Θψ W i ψ (σ W : ℂ) s with hb0
  set b0' := Θψ W i ψ (σ W : ℂ) s' with hb0'
  have hl : ∀ (a a' : B.P → ℂ), (∀ p, ‖a p‖ ≤ 2 * (nm p : ℝ) ^ (-W.ι i) * CommonSizeBound W ψ p) →
      (∀ p, ‖a' p‖ ≤ 2 * (nm p : ℝ) ^ (-W.ι i) * CommonSizeBound W ψ p) → ∀ p, ‖pw a (st a') p‖ ≤ cc p * (nm p : ℝ) ^ (-x) := by
    intro a a' h1 h2 p
    refine (norm_pointwise_star_le_four_mul_sq hA (h1 p) (h2 p)).trans ?_
    rw [hι]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (majorant_sq_le_succ_mul_sum_sq W ψ p) (by norm_num)).trans (le_of_eq ?_)) (by positivity)
    simp only [hcc, hk, cl]
    push_cast
    ring
  have hφ := fun (u : LineParameters h) (p : B.P) => (θ_le W i ψ hA.1 hι0 (σ W) u p).1
  have hψ' := fun (u : LineParameters h) (p : B.P) => (θ_le W i ψ hA.1 hι0 (σ W) u p).2
  set l1 := pw a0 (st a0') with hl1
  set l2 := pw a0 (st b0') with hl2
  set l3 := pw b0 (st a0') with hl3
  set l4 := pw b0 (st b0') with hl4
  have b1 := hl a0 a0' (hφ s) (hφ s')
  have b2 := hl a0 b0' (hφ s) (hψ' s')
  have b3 := hl b0 a0' (hψ' s) (hφ s')
  have b4 := hl b0 b0' (hψ' s) (hψ' s')
  let τ2 : ℤ → ℤ → ℝ := fun t t' => ((t + t' : ℤ) : ℝ) + 2 * θ
  let τ3 : ℤ → ℤ → ℝ := fun t t' => ((-(t + t') : ℤ) : ℝ) + -(2 * θ)
  have hpt : ∀ t t' : ℤ, ‖PairingTail W i ψ e₃ (σ W + (t + θ : ℝ) * I) (σ W + (t' + θ : ℝ) * I) s s'‖ ≤
      Φ ^ 3 * (‖tail (sh l1 (((((t - t' : ℤ) : ℝ) + 0 : ℝ) : ℂ) * I)) Yc‖ + ‖tail (sh l2 ((τ2 t t' : ℂ) * I)) Yc‖ +
        ‖tail (sh l3 ((τ3 t t' : ℂ) * I)) Yc‖ + ‖tail (sh l4 (((((t' - t : ℤ) : ℝ) + 0 : ℝ) : ℂ) * I)) Yc‖) := by
    intro t t'
    have hb : ∀ (l : B.P → ℂ) (τ : ℝ), (∀ p, ‖l p‖ ≤ cc p * (nm p : ℝ) ^ (-x)) →
        (Summable fun p => ‖sh l ((τ : ℂ) * I) p‖) ∧ ‖exp (∑' p, sh l ((τ : ℂ) * I) p)‖ ≤ Φ ∧
          ‖lengthTruncatedExponential (sh l ((τ : ℂ) * I)) Yc‖ ≤ Φ := by
      intro l τ hl'
      have hl'' : ∀ p, ‖sh l ((τ : ℂ) * I) p‖ ≤ cc p * (nm p : ℝ) ^ (-x) := fun p => by
        rw [sh, norm_mul, norm_npow _ (placeNorm_pos_of_two_le hA.1 p)]
        simpa using hl' p
      obtain ⟨hs, hb⟩ := hΦb _ hl''
      refine ⟨hs, ?_, (norm_cutExp_le_exp_tsum hA hs hYc0).trans hb⟩
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm hs))).trans hb
    simp only [PairingTail, θφ_sh W i hA.1, θψ_sh W i ψ hA.1, ← ha0, ← ha0', ← hb0, ← hb0', ← hTd, ← hYc, numReg, pointwise_shift_star_shift hA,
      ← hl1, ← hl2, ← hl3, ← hl4, τ2, τ3]
    rw [show ((t : ℝ) + θ - ((t' : ℝ) + θ)) = (((t - t' : ℤ) : ℝ) + 0) by push_cast; ring,
      show ((t : ℝ) + θ - -((t' : ℝ) + θ)) = ((t + t' : ℤ) : ℝ) + 2 * θ by push_cast; ring,
      show (-((t : ℝ) + θ) - ((t' : ℝ) + θ)) = ((-(t + t') : ℤ) : ℝ) + -(2 * θ) by push_cast; ring,
      show (-((t : ℝ) + θ) - -((t' : ℝ) + θ)) = (((t' - t : ℤ) : ℝ) + 0) by push_cast; ring]
    set τa : ℝ := ((t - t' : ℤ) : ℝ) + 0 with hτa
    set τb : ℝ := ((t + t' : ℤ) : ℝ) + 2 * θ with hτb
    set τc : ℝ := ((-(t + t') : ℤ) : ℝ) + -(2 * θ) with hτc
    set τd : ℝ := ((t' - t : ℤ) : ℝ) + 0 with hτd
    obtain ⟨s1, E1, F1⟩ := hb l1 τa b1
    obtain ⟨s2, E2, F2⟩ := hb l2 τb b2
    obtain ⟨s3, E3, F3⟩ := hb l3 τc b3
    obtain ⟨s4, E4, F4⟩ := hb l4 τd b4
    have hD : D (sh a0 (((t : ℝ) + θ : ℝ) * I) + sh b0 (((-((t : ℝ) + θ) : ℝ) : ℂ) * I))
        (st (sh a0' (((t' : ℝ) + θ : ℝ) * I) + sh b0' (((-((t' : ℝ) + θ) : ℝ) : ℂ) * I))) =
        exp (∑' p, sh l1 ((τa : ℂ) * I) p) * exp (∑' p, sh l2 ((τb : ℂ) * I) p) *
          exp (∑' p, sh l3 ((τc : ℂ) * I) p) * exp (∑' p, sh l4 ((τd : ℂ) * I) p) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Summable.tsum_add s1.of_norm s2.of_norm,
        ← Summable.tsum_add (s1.of_norm.add s2.of_norm) s3.of_norm,
        ← Summable.tsum_add ((s1.of_norm.add s2.of_norm).add s3.of_norm) s4.of_norm, D]
      congr 1
      refine tsum_congr fun p => ?_
      rw [hτa, hτb, hτc, hτd,
        show (((t - t' : ℤ) : ℝ) + 0) = ((t : ℝ) + θ - ((t' : ℝ) + θ)) by push_cast; ring,
        show ((t + t' : ℤ) : ℝ) + 2 * θ = ((t : ℝ) + θ - -((t' : ℝ) + θ)) by push_cast; ring,
        show ((-(t + t') : ℤ) : ℝ) + -(2 * θ) = (-((t : ℝ) + θ) - ((t' : ℝ) + θ)) by push_cast; ring,
        show (((t' - t : ℤ) : ℝ) + 0) = (-((t : ℝ) + θ) - -((t' : ℝ) + θ)) by push_cast; ring,
        hl1, hl2, hl3, hl4, ← pointwise_shift_star_shift hA, ← pointwise_shift_star_shift hA, ← pointwise_shift_star_shift hA, ← pointwise_shift_star_shift hA]
      simp only [pw, st, Pi.add_apply, map_add]
      ring
    rw [hD]
    exact four E2 E3 E4 F1 F2 F3
  have hpairs : ∀ (l : B.P → ℂ), (∀ p, ‖l p‖ ≤ cc p * (nm p : ℝ) ^ (-x)) → ∀ (θ₀ : ℝ) (f : ℤ → ℤ → ℤ) (k₀ : ℤ),
      (∀ t, Function.Injective (f t)) → (∀ t ∈ J, ∀ t' ∈ J, (k₀ : ℝ) ≤ f t t' ∧ (f t t' : ℝ) ≤ k₀ + 7 * T) →
      ∑ t ∈ J, ∑ t' ∈ J, ‖tail (sh l ((((f t t' : ℝ) + θ₀ : ℝ) : ℂ) * I)) Yc‖ ≤ 3 * T * S₀ := by
    intro l hl' θ₀ f k₀ hf hm
    refine (pairs J f (Finset.Icc k₀ (k₀ + ⌈7 * T⌉₊)) (fun q => ‖tail (sh l ((((q : ℝ) + θ₀ : ℝ) : ℂ) * I)) Yc‖)
      (fun _ => norm_nonneg _) hf fun t ht t' ht' => ?_).trans
      (mul_le_mul ?_ (hwin l hl' θ₀ k₀) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by linarith))
    · obtain ⟨h1, h2⟩ := hm t ht t' ht'
      refine Finset.mem_Icc.2 ⟨by exact_mod_cast h1, ?_⟩
      have : (f t t' : ℝ) ≤ ((k₀ + ⌈7 * T⌉₊ : ℤ) : ℝ) := by push_cast; linarith [Nat.le_ceil (7 * T)]
      exact_mod_cast this
    · rcases J.eq_empty_or_nonempty with rfl | hne
      · simp; linarith
      have hsub : J ⊆ Finset.Icc (J.min' hne) (J.max' hne) := fun t ht => Finset.mem_Icc.2 ⟨J.min'_le t ht, J.le_max' t ht⟩
      have hc := Finset.card_le_card hsub
      rw [Int.card_Icc] at hc
      have hle : J.min' hne ≤ J.max' hne := J.min'_le _ (J.max'_mem hne)
      have hc' : (J.card : ℤ) ≤ J.max' hne + 1 - J.min' hne := by omega
      have hc'' : (J.card : ℝ) ≤ ((J.max' hne + 1 - J.min' hne : ℤ) : ℝ) := by exact_mod_cast hc'
      push_cast at hc''
      linarith [(hJ _ (J.min'_mem hne)).1, (hJ _ (J.max'_mem hne)).2]
  have p1 := hpairs l1 b1 0 (fun t t' => t - t') ⌈-(3 * T)⌉ (fun t a b h => by simpa using h) fun t ht t' ht' => by
    obtain ⟨u1, u2⟩ := hJ t ht; obtain ⟨v1, v2⟩ := hJ t' ht'
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (-(3 * T)), Int.le_ceil (-(3 * T))]
  have p2 := hpairs l2 b2 (2 * θ) (fun t t' => t + t') ⌈T - 2 * θ - 1⌉ (fun t a b h => by simpa using h) fun t ht t' ht' => by
    obtain ⟨u1, u2⟩ := hJ t ht; obtain ⟨v1, v2⟩ := hJ t' ht'
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (T - 2 * θ - 1), Int.le_ceil (T - 2 * θ - 1)]
  have p3 := hpairs l3 b3 (-(2 * θ)) (fun t t' => -(t + t')) ⌈2 * θ - 6 * T - 1⌉ (fun t a b h => by simpa using h) fun t ht t' ht' => by
    obtain ⟨u1, u2⟩ := hJ t ht; obtain ⟨v1, v2⟩ := hJ t' ht'
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (2 * θ - 6 * T - 1), Int.le_ceil (2 * θ - 6 * T - 1)]
  have p4 := hpairs l4 b4 0 (fun t t' => t' - t) ⌈-(3 * T)⌉ (fun t a b h => by simpa using h) fun t ht t' ht' => by
    obtain ⟨u1, u2⟩ := hJ t ht; obtain ⟨v1, v2⟩ := hJ t' ht'
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (-(3 * T)), Int.le_ceil (-(3 * T))]
  refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => hpt t t').trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add p1 p2) p3) p4) (by positivity)).trans ?_
  have hpow : L ^ (4 * r' + 2) ≤ KL * T ^ (ε / 2) := by
    have h1 : L ≤ 1 / δ * T ^ δ := (Real.log_le_rpow_div (by linarith) hδ0).trans (le_of_eq (by ring))
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast (by linarith), hKL, hδ]
    congr 2
    field_simp
  have hT32 : T * Real.sqrt T = T ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]
    norm_num
  have hκ4 : κ ^ 4 = K ^ 4 * T ^ (ε / 2) := by
    rw [hκd, mul_pow, ← Real.rpow_mul_natCast (by linarith)]
    congr 2
    ring
  calc Φ ^ 3 * (3 * T * S₀ + 3 * T * S₀ + 3 * T * S₀ + 3 * T * S₀)
      = 36 * Real.sqrt KB * κ ^ 4 * L ^ (4 * r' + 2) * (T * Real.sqrt T) := by
        rw [hΦ, hS₀]; ring
    _ ≤ 36 * Real.sqrt KB * κ ^ 4 * (KL * T ^ (ε / 2)) * (T * Real.sqrt T) := by gcongr
    _ = 36 * Real.sqrt KB * K ^ 4 * KL * T ^ ε * T ^ (3 / 2 : ℝ) := by
        rw [hκ4, hT32, show T ^ ε = T ^ (ε / 2) * T ^ (ε / 2) by rw [← Real.rpow_add (by linarith), add_halves]]
        ring
    _ ≤ _ := by gcongr; linarith

end ArtinGaloisProofs.PairingTailMeanProof

theorem ArtinGalois.MeanValueTheory.spacedPointMean_holds : ArtinGalois.MeanValueTheory.FlatDifferenceMeanReduction := by
  intro _ hG hS hSS B c Y p _ hY _
  refine ⟨0, fun e₂ _ => ⟨max 2 ((3 * ((((ArtinGalois.HankelTransformContinuation.hh B p.natDegree + 1) * (4 * (ArtinGalois.HankelTransformContinuation.hh B p.natDegree + 1)) : ℕ) : ℝ) *
    (2 * c.C + 2)) + 2) / c.ϑ), fun e₃ he₃ => ⟨0, fun e₄ _ => ⟨0, 0, fun W _ hW => ?_⟩⟩⟩⟩
  refine ArtinGaloisProofs.PairingTailMeanProof.main hG hS hSS Y hY p.natDegree 0 e₃ ((le_max_left _ _).trans he₃) W hW ?_
  have hC : 1 ≤ c.C := hW.A1.2.2.1
  have hϑ : 0 < c.ϑ := by simp only [ArtinGalois.AW.Consts.ϑ]; positivity
  have := (div_le_iff₀ hϑ).1 ((le_max_right _ _).trans he₃)
  linarith
