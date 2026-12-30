import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.PairSeriesBound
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

section gen
variable {B : Base} (hAx : B.toPlaces.HasBoundedNormMultiplicity)
include hAx

lemma pairSeries_shift_shift (A C : B.P → ℂ) (u v : ℂ) : pr (sh A u) (sh C v) = pr (sh A (u + v)) C := by
  unfold pr
  refine tsum_congr fun p => ?_
  obtain ⟨-, hnb, -, h2⟩ := ArtinGaloisProofs.A6Mono.bar_facts hAx p
  have hne : (nm p : ℂ) ≠ 0 := by exact_mod_cast (show nm p ≠ 0 by omega)
  simp only [sh, hnb]
  rw [neg_add, Complex.cpow_add _ _ hne]
  ring

lemma summable_sh_mul_sh_bar (A C : B.P → ℂ) (hA : ∀ x > (0 : ℝ), Summable fun p => ‖sh A x p‖ ^ 2)
    (hC : ∀ x > (0 : ℝ), Summable fun p => ‖sh C x p‖ ^ 2) (u v : ℂ) (h : 0 < (u + v).re) :
    Summable fun p => sh A u p * sh C v (bar p) := by
  set x := (u + v).re with hx
  have hs := (ArtinGaloisProofs.A6Mono.norm_pairing_sq_le_normSq_mul hAx (sh A ((x / 2 : ℝ) : ℂ)) (sh C ((x / 2 : ℝ) : ℂ))
    (hA _ (by positivity)) (hC _ (by positivity))).1
  refine Summable.of_norm (hs.congr fun p => ?_)
  obtain ⟨-, hnb, -, -⟩ := ArtinGaloisProofs.A6Mono.bar_facts hAx p
  rw [norm_mul, norm_mul, norm_sh' hAx, norm_sh' hAx, norm_sh' hAx, norm_sh' hAx, hnb]
  have hn := norm_primePower_pos hAx p
  simp only [Complex.ofReal_re]
  have e : (nm p : ℝ) ^ (-(x / 2)) * (nm p : ℝ) ^ (-(x / 2)) = (nm p : ℝ) ^ (-u.re) * (nm p : ℝ) ^ (-v.re) := by
    rw [← Real.rpow_add hn, ← Real.rpow_add hn, hx, add_re]; ring_nf
  linear_combination (‖A p‖ * ‖C (bar p)‖) * e

lemma pairSeries_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → B.P → ℂ) (y : κ → B.P → ℂ)
    (h : ∀ i j, Summable fun p => x i p * y j (bar p)) :
    pr (∑ i, x i) (∑ j, y j) = ∑ i, ∑ j, pr (x i) (y j) := by
  unfold pr
  simp only [Finset.sum_apply, Finset.sum_mul_sum]
  rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum fun j _ => h i j

lemma pairSeries_sub_right (x y z : B.P → ℂ) (hy : Summable fun p => x p * y (bar p)) (hz : Summable fun p => x p * z (bar p)) :
    pr x (y - z) = pr x y - pr x z := by
  unfold pr
  simp only [Pi.sub_apply, mul_sub]
  exact Summable.tsum_sub hy hz

lemma st_st (a : B.P → ℂ) : st (st a) = a := by
  funext p; simp [st, (ArtinGaloisProofs.A6Mono.bar_facts hAx p).1]

lemma off_st (S : Finset B.V) (a : B.P → ℂ) : off S (st a) = st (off S a) := by
  funext p; simp only [off, st, (ArtinGaloisProofs.A6Mono.bar_facts hAx p).2.2.1]; split_ifs <;> simp
end gen

lemma summable_norm_sh_dat_W0_sq (A : Ana) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (hk : BaseField k) (R : ℕ) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) : ∀ π₁ : Form k, (base T).rank π₁ ≤ R → ∀ x > (0 : ℝ),
      Summable fun p => ‖sh ((W0 T Tw n gc).dat π₁) x p‖ ^ 2 := by
  obtain ⟨A₀, hA₀⟩ := A.a4 k k' L K hS T hk
  obtain ⟨C, -, hC⟩ := hA₀ (max A₀ R) (le_max_left _ _)
  have h4 := hC 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hcR : R ≤ 2 * max A₀ R + 1 := by omega
  exact fun π₁ h x hx => h4.summ π₁ (h.trans hcR) x hx

lemma dat_star (A : Ana) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (hk : BaseField k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ)
    (π₁ : Form k) : (W0 T Tw n gc).dat (conjugateDualForm π₁) = st ((W0 T Tw n gc).dat π₁) := by
  have hAx : (base T).toPlaces.HasBoundedNormMultiplicity := A.pl k
  show off _ ((base T).dat (conjugateDualForm π₁)) = st (off _ ((base T).dat π₁))
  rw [((A.b41 k k' L K hS T gc hk).2 π₁).2.2.2, off_st hAx]

theorem continuation_line_second_form : CPLine2 := by
  intro A k _ _ k' L K _ _ hS T gc hk R Tw n m m' π π' hR hR' u s hus
  have hAx : (base T).toPlaces.HasBoundedNormMultiplicity := A.pl k
  have hsumm := summable_norm_sh_dat_W0_sq A T hk R Tw n gc
  have hBa := continuation_base A k k' L K hS T gc hk
  have hrk : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hR
  have hrk' : ∀ b, (base T).rank (π' b) ≤ R := fun b =>
    (Finset.single_le_sum (f := fun b => (base T).rank (π' b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans hR'
  have hrks : ∀ b, (base T).rank (conjugateDualForm (π' b)) ≤ R := fun b => by rw [(hBa (π' b)).2.2]; exact hrk' b
  obtain ⟨C, -, hDE⟩ := pairFactor_entire_continuation A k k' L K hS T gc hk R
  obtain ⟨K0, -, hDE'⟩ := hDE Tw n 1 0 le_rfl
  set W := W0 T Tw n gc
  have hform : ∀ a b, DEz W (π a) (π' b) (u a - s b) =
      (if π a = π' b then u a - s b else 1) * exp (pr (sh (W.dat (π a)) (u a - s b)) (st (W.dat (π' b)))) := by
    intro a b
    rw [(hDE' (π a) (π' b) (hrk a) (hrk' b)).2.1 _ (hus a b).1]
    unfold D
    split_ifs <;> first | rfl | contradiction
  have hx : ∀ a b, Summable fun p => sh (W.dat (π a)) (u a) p *
      (sh (W.dat (conjugateDualForm (π' b))) (-s b) - sh (W.dat (π' b)) (s b)) (bar p) := by
    intro a b
    simp only [Pi.sub_apply, mul_sub]
    exact (summable_sh_mul_sh_bar hAx _ _ (hsumm _ (hrk a)) (hsumm _ (hrks b)) _ _ (by simpa [sub_eq_add_neg] using (hus a b).1)).sub
      (summable_sh_mul_sh_bar hAx _ _ (hsumm _ (hrk a)) (hsumm _ (hrk' b)) _ _ (hus a b).2)
  have hD : D (bd T Tw n gc π u) (ShiftedDualDifferenceSum T Tw n gc π' s) = ∏ a, ∏ b,
      (exp (pr (sh (W.dat (π a)) (u a - s b)) (st (W.dat (π' b)))) *
        exp (-pr (sh (W.dat (π a)) (u a + s b)) (W.dat (π' b)))) := by
    unfold D bd ShiftedDualDifferenceSum
    rw [pairSeries_sum_sum hAx _ _ hx, Complex.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [pairSeries_sub_right hAx _ _ _ (summable_sh_mul_sh_bar hAx _ _ (hsumm _ (hrk a)) (hsumm _ (hrks b)) _ _
        (by simpa [sub_eq_add_neg] using (hus a b).1))
      (summable_sh_mul_sh_bar hAx _ _ (hsumm _ (hrk a)) (hsumm _ (hrk' b)) _ _ (hus a b).2),
      pairSeries_shift_shift hAx, pairSeries_shift_shift hAx, dat_star A T hk gc Tw n, ← sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add]
  rw [hD, mul_comm]
  unfold MatchedPoleProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [hform a b]
  split_ifs <;> first | ring | contradiction

end ArtinGaloisProofs.PsiContinuation
