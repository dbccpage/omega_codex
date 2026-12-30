import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.Summability
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PsiContinuation
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

lemma summable_mul_sh_div_sqrt_deg {B : Base} (hAx : B.toPlaces.HasBoundedNormMultiplicity) (A : B.P → ℂ) (hA : ∀ x > (0 : ℝ), Summable fun p => ‖sh A x p‖ ^ 2)
    (u : ℂ) (hu : 1 / 2 < u.re) : Summable fun p => mu p * sh A u p / (Real.sqrt (deg p) : ℂ) := by
  set ε : ℝ := (u.re - 1 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h1 := hA ε hε0
  have h2 := ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hAx (2 * (u.re - ε)) (by rw [hε]; linarith)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) ((h1.add h2).div_const 2))
  have hn := norm_primePower_pos hAx p
  have hdeg : (1 : ℝ) ≤ Real.sqrt (deg p) := by
    rw [Real.one_le_sqrt]
    have hd : 1 ≤ deg p := PNat.pos p.1.2.2
    exact_mod_cast hd
  have hmu : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have e1 : ‖sh A u p‖ = ‖A p‖ * (nm p : ℝ) ^ (-ε) * (nm p : ℝ) ^ (-(u.re - ε)) := by
    rw [norm_sh' hAx, mul_assoc, ← Real.rpow_add hn]; ring_nf
  have e2 : ‖sh A ε p‖ ^ 2 = (‖A p‖ * (nm p : ℝ) ^ (-ε)) ^ 2 := by rw [norm_sh' hAx]; simp
  have e3 : (nm p : ℝ) ^ (-(2 * (u.re - ε))) = ((nm p : ℝ) ^ (-(u.re - ε))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; ring_nf
  rw [e2, e3]
  have hb : ‖sh A u p‖ ≤ ((‖A p‖ * (nm p : ℝ) ^ (-ε)) ^ 2 + ((nm p : ℝ) ^ (-(u.re - ε))) ^ 2) / 2 := by
    rw [e1]; nlinarith [sq_nonneg (‖A p‖ * (nm p : ℝ) ^ (-ε) - (nm p : ℝ) ^ (-(u.re - ε)))]
  calc ‖(mu p : ℂ)‖ * ‖sh A u p‖ / Real.sqrt (deg p) ≤ ‖sh A u p‖ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (sh A u p), norm_nonneg (mu p : ℂ)]
    _ ≤ _ := hb

lemma sum_sym {m : ℕ} (P : Fin m → Fin m → ℂ) (h : ∀ a b, P a b = P b a) :
    ∑ a, ∑ b, P a b = ∑ a, P a a + 2 * ∑ a, ∑ b, (if a < b then P a b else 0) := by
  have e : ∀ a b, P a b = (if a < b then P a b else 0) + (if a = b then P a b else 0) + (if b < a then P a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h1 | h1 | h1
    · simp [h1, h1.ne, not_lt.2 h1.le]
    · simp [h1]
    · simp [h1, h1.ne', not_lt.2 h1.le]
  have e3 : ∑ a, ∑ b, (if b < a then P a b else 0) = ∑ a, ∑ b, (if a < b then P a b else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h]
  calc ∑ a, ∑ b, P a b = ∑ a, ∑ b, ((if a < b then P a b else 0) + (if a = b then P a b else 0) +
        (if b < a then P a b else 0)) := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e a b
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, e3]
        ring

theorem continuation_line : CPLine := by
  intro A k _ _ k' L K _ _ hS T gc hk R Tw n m π hR u hu
  have hAx : (base T).toPlaces.HasBoundedNormMultiplicity := A.pl k
  have hsumm := summable_norm_sh_dat_W0_sq A T hk R Tw n gc
  have hBa := continuation_base A k k' L K hS T gc hk
  have hrk : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hR
  have hrks : ∀ b, (base T).rank (conjugateDualForm (π b)) ≤ R := fun b => by rw [(hBa (π b)).2.2]; exact hrk b
  obtain ⟨C, -, hDE⟩ := pairFactor_entire_continuation A k k' L K hS T gc hk R
  obtain ⟨K0, -, hDE'⟩ := hDE Tw n 1 0 le_rfl
  set W := W0 T Tw n gc
  set x : Fin m → (base T).P → ℂ := fun a => sh (W.dat (π a)) (u a) with hxdef
  set M : Fin m → ℂ := fun a => ∑' p, mu p * x a p / (Real.sqrt (deg p) : ℂ) with hM
  set P : Fin m → Fin m → ℂ := fun a b => pr (x a) (x b) with hP
  have hxx : ∀ a b, Summable fun p => x a p * x b (bar p) := fun a b =>
    summable_sh_mul_sh_bar hAx _ _ (hsumm _ (hrk a)) (hsumm _ (hrk b)) _ _ (by rw [add_re]; linarith [hu a, hu b])
  have hsymP : ∀ a b, P a b = P b a := fun a b => ArtinGaloisProofs.A6Mono.pairing_comm₂ hAx _ _
  have hAsC : ∀ a, AsC W 1 (π a) (u a) = u a * exp (M a + P a a / 2) := by
    intro a
    obtain ⟨-, -, -, he, -⟩ := continuation_asai A k k' L K hS T gc hk R Tw n (π a) (hrk a)
    rw [he _ (hu a)]
    unfold Apm
    simp only [Units.val_one, Int.cast_one, one_mul]
    rfl
  have hDz : ∀ a b, DEz W (π a) (conjugateDualForm (π b)) (u a + u b) = (if π a = conjugateDualForm (π b) then u a + u b else 1) * exp (P a b) := by
    intro a b
    rw [(hDE' (π a) (conjugateDualForm (π b)) (hrk a) (hrks b)).2.1 _ (by rw [add_re]; linarith [hu a, hu b])]
    unfold D
    rw [dat_star A T hk gc Tw n, st_st hAx]
    have : pr (sh (W.dat (π a)) (u a + u b)) (W.dat (π b)) = P a b := by
      rw [hP]; simp only [hxdef]; rw [pairSeries_shift_shift hAx]
    rw [this]
  have hApm : Apm 1 (bd T Tw n gc π u) = exp (∑ a, M a + (∑ a, ∑ b, P a b) / 2) := by
    unfold Apm bd
    simp only [Units.val_one, Int.cast_one, one_mul]
    congr 1
    rw [pairSeries_sum_sum hAx _ _ hxx]
    congr 1
    simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_div]
    exact Summable.tsum_finsetSum fun a _ => summable_mul_sh_div_sqrt_deg hAx _ (hsumm _ (hrk a)) (u a) (hu a)
  rw [hApm]
  have hL1 : ∏ a, 2 * AsC W 1 (π a) (u a) = (∏ a, 2 * u a) * exp (∑ a, (M a + P a a / 2)) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hAsC]; ring
  have hL2 : (∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else u a + u b) *
      DEz W (π a) (conjugateDualForm (π b)) (u a + u b) else 1) =
      (∏ a, ∏ b, if a < b then u a + u b else 1) * exp (∑ a, ∑ b, if a < b then P a b else 0) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [hDz]
    split_ifs <;> (try simp only [Complex.exp_zero, mul_one, one_mul]) <;> first | rfl | contradiction | ring
  have hR1 : (∏ a, ∏ b, if a ≤ b then u a + u b else 1) =
      (∏ a, 2 * u a) * ∏ a, ∏ b, if a < b then u a + u b else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have e : ∀ b, (if a ≤ b then u a + u b else 1) =
        (if a = b then u a + u b else 1) * (if a < b then u a + u b else 1) := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.le, h.ne]
      · simp [h]
      · simp [not_le.2 h, h.ne', not_lt.2 h.le]
    rw [Finset.prod_congr rfl fun b _ => e b, Finset.prod_mul_distrib, Finset.prod_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring
  rw [hL1, hL2, hR1, sum_sym P hsymP]
  have e2 : ∑ a, M a + (∑ a, P a a + 2 * ∑ a, ∑ b, (if a < b then P a b else 0)) / 2 =
      ∑ a, (M a + P a a / 2) + ∑ a, ∑ b, (if a < b then P a b else 0) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]; ring
  rw [e2, Complex.exp_add]
  ring

end ArtinGaloisProofs.PsiContinuation
