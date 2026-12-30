import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.ZeroFactorization
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.CircleAvoidingPoints
set_option autoImplicit false
open Complex Metric Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem prod_norm_ge {S : Finset ℂ} {d : ℂ → ℕ} {z : ℂ} {δ : ℝ} (hδ0 : 0 < δ)
    (h : ∀ a ∈ S, δ ≤ ‖z - a‖) : δ ^ (∑ a ∈ S, d a) ≤ ‖∏ a ∈ S, (z - a) ^ d a‖ := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a ha => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ hδ0.le (h a ha) _

theorem prod_norm_le {S : Finset ℂ} {d : ℂ → ℕ} {z : ℂ} {B : ℝ}
    (h : ∀ a ∈ S, ‖z - a‖ ≤ B) : ‖∏ a ∈ S, (z - a) ^ d a‖ ≤ B ^ (∑ a ∈ S, d a) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a ha => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h a ha) _

theorem re_lower (F : ℂ → ℂ) (c : ℂ) (ρ Mb : ℝ) (hρ : 0 < ρ) (hMb : 0 < Mb) (hF : AnalyticOnNhd ℂ F (ball c ρ))
    (hRe : ∀ w ∈ ball c ρ, (F w).re ≤ Mb) (w : ℂ) (hw : ‖w - c‖ ≤ 2 * ρ / 3) :
    -(4 * Mb + 5 * |(F c).re|) ≤ (F w).re := by
  set F₀ : ℂ → ℂ := fun v => F (v + c) - ((F c).im : ℂ) * I with hF₀
  have hd : DifferentiableOn ℂ F₀ (ball 0 ρ) := by
    intro v hv
    have hv' : v + c ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm] at hv ⊢; simpa using hv
    have := (hF (v + c) hv').differentiableAt.comp v (differentiableAt_id.add_const c)
    exact (this.sub_const _).differentiableWithinAt
  have hmaps : MapsTo F₀ (ball 0 ρ) {z | z.re ≤ Mb} := by
    intro v hv
    have hv' : v + c ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm] at hv ⊢; simpa using hv
    show (F₀ v).re ≤ Mb
    simp only [hF₀, sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, sub_self]
    simpa using hRe _ hv'
  have hv : w - c ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right]; linarith
  have hbc := Complex.borelCaratheodory hMb hd hmaps hρ hv
  have h0 : ‖F₀ 0‖ = |(F c).re| := by
    simp only [hF₀, zero_add]
    have : F c - ((F c).im : ℂ) * I = ((F c).re : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [h0] at hbc
  have hx := norm_nonneg (w - c)
  have hden : ρ / 3 ≤ ρ - ‖w - c‖ := by linarith
  have hden0 : 0 < ρ - ‖w - c‖ := by linarith
  have t1 : 2 * Mb * ‖w - c‖ / (ρ - ‖w - c‖) ≤ 4 * Mb := by
    rw [div_le_iff₀ hden0]; nlinarith
  have t2 : |(F c).re| * (ρ + ‖w - c‖) / (ρ - ‖w - c‖) ≤ 5 * |(F c).re| := by
    rw [div_le_iff₀ hden0]; nlinarith [abs_nonneg (F c).re]
  have hre : (F₀ (w - c)).re = (F w).re := by
    simp [hF₀]
  have h3 := Complex.abs_re_le_norm (F₀ (w - c))
  rw [hre] at h3
  have h4 := neg_abs_le (F w).re
  linarith

theorem divisor_nonneg_of_entire (M : ℂ → ℂ) (hM : Differentiable ℂ M) (U : Set ℂ) (a : ℂ) :
    0 ≤ MeromorphicOn.divisor M U a := by
  by_cases ha : a ∈ U
  · have hmer : MeromorphicOn M U := fun z _ => (hM.analyticAt z).meromorphicAt
    rw [MeromorphicOn.divisor_apply hmer ha, (hM.analyticAt a).meromorphicOrderAt_eq]
    cases analyticOrderAt M a <;> simp
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ ha]

theorem count_le (M : ℂ → ℂ) (hM : Differentiable ℂ M) (s₁ : ℂ) (h1 : M s₁ ≠ 0) (ρ B : ℝ) (hρ : 0 < ρ) (hB : 1 ≤ B)
    (hbound : ∀ z ∈ sphere s₁ (2 * ρ), ‖M z‖ ≤ B) (S : Finset ℂ) (d : ℂ → ℕ) (hS : ∀ a ∈ S, a ∈ ball s₁ ρ)
    (hd : ∀ a ∈ S, ((d a : ℕ) : ℤ) = MeromorphicOn.divisor M (ball s₁ ρ) a) :
    ((∑ a ∈ S, d a : ℕ) : ℝ) ≤ Real.log (B / ‖M s₁‖) / Real.log 2 := by
  have hA : AnalyticOnNhd ℂ M (closedBall s₁ |2 * ρ|) := fun z _ => hM.analyticAt z
  have J := AnalyticOnNhd.sum_divisor_le (c := s₁) (r := ρ) (R := 2 * ρ) (by rw [abs_of_pos hρ]; exact hρ)
    (by rw [abs_of_pos hρ, abs_of_pos (by linarith)]; linarith) hB hA h1
    (by rw [abs_of_pos (by linarith)]; exact hbound)
  rw [abs_of_pos hρ, show 2 * ρ / ρ = 2 by field_simp] at J
  set Dc := MeromorphicOn.divisor M (closedBall s₁ ρ) with hDc
  have hmer : MeromorphicOn M (closedBall s₁ ρ) := fun z _ => (hM.analyticAt z).meromorphicAt
  have hmerb : MeromorphicOn M (ball s₁ ρ) := fun z _ => (hM.analyticAt z).meromorphicAt
  have heq : ∀ a ∈ S, Dc a = ((d a : ℕ) : ℤ) := by
    intro a ha
    rw [hd a ha, hDc, MeromorphicOn.divisor_apply hmer (ball_subset_closedBall (hS a ha)),
      MeromorphicOn.divisor_apply hmerb (hS a ha)]
  have hfin := Dc.finiteSupport (isCompact_closedBall s₁ ρ)
  set T := hfin.toFinset
  have hsum : ∑ᶠ u, Dc u = ∑ u ∈ S ∪ T, Dc u := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, T, Set.Finite.mem_toFinset]
    exact Or.inr hu
  have hle : ∑ a ∈ S, Dc a ≤ ∑ u ∈ S ∪ T, Dc u :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun u _ _ => divisor_nonneg_of_entire M hM _ u)
  have hS' : ∑ a ∈ S, Dc a = ((∑ a ∈ S, d a : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl heq
  rw [hsum] at J
  calc ((∑ a ∈ S, d a : ℕ) : ℝ) = (((∑ a ∈ S, d a : ℕ) : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ ((∑ u ∈ S ∪ T, Dc u : ℤ) : ℝ) := by rw [← hS']; exact_mod_cast hle
    _ ≤ _ := J

end ArtinGaloisProofs.a12_as
