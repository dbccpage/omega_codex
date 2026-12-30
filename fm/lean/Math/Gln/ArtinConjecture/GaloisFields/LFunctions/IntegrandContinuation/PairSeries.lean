import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.EpsilonFactor
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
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

lemma entire_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z : ℂ, 0 < z.re → f z = g z) : f = g := by
  funext z
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun w _ => hf.analyticAt w) (fun w _ => hg.analyticAt w)
    isPreconnected_univ (Set.mem_univ (1 : ℂ)) ?_ (Set.mem_univ z)
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hU.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with w hw using h w hw

lemma norm_off_le {B : Base} (S : Finset B.V) (a : B.P → ℂ) (p : B.P) : ‖off S a p‖ ≤ ‖a p‖ := by
  unfold off; split_ifs <;> simp

lemma norm_pairSeries_le_of_one_le_re {B : Base} (hAx : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (KB t : ℝ) (ht : 0 < t)
    (ha : ∀ p, ‖a p‖ ≤ KB * (nm p : ℝ) ^ (-t)) (ha' : ∀ p, ‖a' p‖ ≤ KB * (nm p : ℝ) ^ (-t)) (z : ℂ) (hz : 1 ≤ z.re) :
    ‖pr (sh a z) (st a')‖ ≤ KB ^ 2 * ∑' p : B.P, (nm p : ℝ) ^ (-(1 + 2 * t)) := by
  have hs := ArtinGaloisProofs.A6Mono.summable_placeNorm_rpow_neg hAx (1 + 2 * t) (by linarith)
  have hterm : ∀ p, ‖sh a z p * st a' (bar p)‖ ≤ KB ^ 2 * (nm p : ℝ) ^ (-(1 + 2 * t)) := by
    intro p
    obtain ⟨hbb, -, -, h2⟩ := ArtinGaloisProofs.A6Mono.bar_facts hAx p
    have hn : (0 : ℝ) < nm p := by exact_mod_cast (show 0 < nm p by omega)
    have hn1 : (1 : ℝ) ≤ nm p := by exact_mod_cast (show 1 ≤ nm p by omega)
    simp only [sh, st, hbb, norm_mul, Complex.norm_conj]
    rw [norm_natCast_cpow_of_pos (by omega), neg_re]
    have e1 : (nm p : ℝ) ^ (-z.re) ≤ (nm p : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have e2 : (nm p : ℝ) ^ (-(1 + 2 * t)) = (nm p : ℝ) ^ (-t) * (nm p : ℝ) ^ (-(1 : ℝ)) * (nm p : ℝ) ^ (-t) := by
      rw [← Real.rpow_add hn, ← Real.rpow_add hn]; ring_nf
    rw [e2]
    have h0 : 0 ≤ (nm p : ℝ) ^ (-z.re) := by positivity
    have hKa : ‖a p‖ ≤ KB * (nm p : ℝ) ^ (-t) := ha p
    have hKa' : ‖a' p‖ ≤ KB * (nm p : ℝ) ^ (-t) := ha' p
    have hK0 : 0 ≤ KB * (nm p : ℝ) ^ (-t) := (norm_nonneg _).trans hKa
    calc ‖a p‖ * (nm p : ℝ) ^ (-z.re) * ‖a' p‖ ≤ (KB * (nm p : ℝ) ^ (-t)) * (nm p : ℝ) ^ (-(1 : ℝ)) * (KB * (nm p : ℝ) ^ (-t)) :=
          mul_le_mul (mul_le_mul hKa e1 h0 hK0) hKa' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : Summable fun p => ‖sh a z p * st a' (bar p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hs.mul_left _)
  calc ‖pr (sh a z) (st a')‖ ≤ ∑' p, ‖sh a z p * st a' (bar p)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' p, KB ^ 2 * (nm p : ℝ) ^ (-(1 + 2 * t)) := hsum.tsum_le_tsum hterm (hs.mul_left _)
    _ = _ := tsum_mul_left

theorem pairFactor_entire_continuation : PairFactorEntireContinuation := by
  intro A k _ _ k' L K _ _ hS T gc hk R
  obtain ⟨C, hC⟩ := A.l1 k k' L K hS T gc hk R
  have hAx : (places k).HasBoundedNormMultiplicity := A.pl k
  obtain ⟨KB, hKB⟩ := (A.b41 k k' L K hS T gc hk).1 R
  have hBa := continuation_base A k k' L K hS T gc hk
  have hth : 0 < th R := by unfold th; positivity
  refine ⟨max C 1, le_max_right _ _, fun Tw n σ b hσ => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hC Tw n σ hσ
  set K₂ : ℝ := Real.exp (KB ^ 2 * ∑' p : (base T).P, (nm p : ℝ) ^ (-(1 + 2 * th R))) with hK₂
  refine ⟨max K₁ 0 + K₂, by positivity, fun π π' hπ hπ' => ?_⟩
  obtain ⟨g, hg, hgb⟩ := hK₁ π π' hπ hπ'
  have hex : ∃ G, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' G := ⟨g, hg⟩
  have hDEz : DEz (W0 T Tw n gc) π π' = g := by
    have e : DEz (W0 T Tw n gc) π π' = hex.choose := by unfold DEz; rw [dif_pos hex]
    rw [e]
    exact entire_eq hex.choose_spec.1 hg.1 fun z hz => by rw [hex.choose_spec.2 z hz, hg.2 z hz]
  rw [hDEz]
  refine ⟨hg.1, fun z hz => by rw [hg.2 z hz]; split_ifs <;> first | rfl | contradiction, fun z hz1 hz2 => ?_⟩
  have hc1 := (hBa π).2.1
  have hc2 := (hBa π').2.1
  set base' := (base T).cond π * (base T).cond π' * (2 + ‖z‖) with hbase
  have hb1 : 2 + ‖z‖ ≤ base' := by
    have : 1 ≤ (base T).cond π * (base T).cond π' := one_le_mul_of_one_le_of_one_le hc1 hc2
    nlinarith [norm_nonneg z]
  have hb0 : 1 ≤ base' := by linarith [norm_nonneg z]
  have hexp : C * σ ≤ max C 1 * σ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hK2 : 0 ≤ K₂ := (Real.exp_pos _).le
  rcases le_or_gt z.re 1 with h1 | h1
  · calc ‖g z‖ ≤ K₁ * base' ^ (C * σ) := hgb z hz1 h1
      _ ≤ max K₁ 0 * base' ^ (max C 1 * σ) :=
          mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hb0 hexp) (by positivity) (le_max_right _ _)
      _ ≤ _ := by
          have : 0 ≤ K₂ * base' ^ (max C 1 * σ) := by positivity
          nlinarith
  · rw [hg.2 z (by linarith), norm_mul]
    have hd : ∀ π₁ : Form k, (base T).rank π₁ ≤ R → ∀ p, ‖(W0 T Tw n gc).dat π₁ p‖ ≤ KB * (nm p : ℝ) ^ (-th R) :=
      fun π₁ h p => (norm_off_le _ _ p).trans (hKB π₁ p h)
    have hpr := norm_pairSeries_le_of_one_le_re hAx ((W0 T Tw n gc).dat π) ((W0 T Tw n gc).dat π') KB (th R) hth (hd π hπ) (hd π' hπ') z h1.le
    have hD : ‖D (sh ((W0 T Tw n gc).dat π) z) (st ((W0 T Tw n gc).dat π'))‖ ≤ K₂ := by
      unfold D
      rw [Complex.norm_exp, hK₂]
      exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hpr)
    have hif : ∀ (c : Prop) [Decidable c], ‖(if c then z else 1 : ℂ)‖ ≤ 2 + ‖z‖ := by
      intro c _
      split_ifs
      · linarith [norm_nonneg z]
      · rw [norm_one]; linarith [norm_nonneg z]
    have hpow : base' ≤ base' ^ (max C 1 * σ) := by
      conv_lhs => rw [← Real.rpow_one base']
      exact Real.rpow_le_rpow_of_exponent_le hb0 (by nlinarith [le_max_right C 1])
    calc _ ≤ (2 + ‖z‖) * K₂ := mul_le_mul (hif _) hD (norm_nonneg _) (by linarith [norm_nonneg z])
      _ ≤ base' ^ (max C 1 * σ) * K₂ := mul_le_mul_of_nonneg_right (hb1.trans hpow) hK2
      _ ≤ _ := by
          have : 0 ≤ max K₁ 0 * base' ^ (max C 1 * σ) := by positivity
          nlinarith

end ArtinGaloisProofs.PsiContinuation
