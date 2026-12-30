import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.TruncatedMeanFactorization
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem summable_q (hA : B.toPlaces.HasBoundedNormMultiplicity) (K : ℝ) : Summable fun v : B.V => |K| * (B.q v : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨Sq, hSq⟩ := sum_q_rpow_neg_two_bounded hA
  refine summable_of_sum_le (c := |K| * Sq) (fun v => mul_nonneg (abs_nonneg K) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    fun S => ?_
  rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hSq S) (abs_nonneg K)

theorem H_tendsto (hA : B.toPlaces.HasBoundedNormMultiplicity) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (c : Consts) (M : ℝ)
    (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (i : W.Fam) (v : B.V) :
    Tendsto (fun t : ℕ => ∫ h, LocalGroupFactor W i v (part 0 (t : ℝ) a) h ∂W.hμ v) atTop (𝓝 (∫ h, LocalGroupFactor W i v a h ∂W.hμ v)) := by
  haveI := hp v
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (Cv W a v M))
    (fun t => (BM_localGroupFactor W i v _ _ (part_zero hA (t : ℝ) a)).1.aestronglyMeasurable) (integrable_const _)
    (fun t => Eventually.of_forall fun h => localGroupFactor_le W hA c M a ha i v _ (part_le _ a) h)
    (Eventually.of_forall fun h => localGroupFactor_tendsto W hA c M a ha i v h)

theorem tprod_tendsto (hA : B.toPlaces.HasBoundedNormMultiplicity) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (c : Consts) (M K : ℝ)
    (hKm : ∀ i v, ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      ‖∫ h, LocalGroupFactor W i v a h ∂W.hμ v - 1‖ ≤ K * (B.q v : ℝ) ^ (-2 : ℝ))
    (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (i : W.Fam) (Vs₀ : Finset B.V) :
    Tendsto (fun t : ℕ => ∏' v, (1 + u W i Vs₀ (part 0 (t : ℝ) a) v)) atTop
      (𝓝 (∏' v, (1 + u W i Vs₀ a v))) := by
  refine tendsto_tprod_one_add_of_dominated_convergence (summable_q hA K) (fun v => ?_)
    (Eventually.of_forall fun t v => ?_)
  · unfold u
    by_cases hv : v ∈ Vs₀
    · simp only [hv, if_true]; exact tendsto_const_nhds
    · simp only [hv, if_false]; exact (H_tendsto W hA hp c M a ha i v).sub_const 1
  · unfold u
    by_cases hv : v ∈ Vs₀
    · simp only [hv, if_true, norm_zero]
      exact mul_nonneg (abs_nonneg K) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · simp only [hv, if_false]
      refine (hKm i v _ fun p => (part_le _ a p).trans (ha p)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem Phi_tendsto (hA : B.toPlaces.HasBoundedNormMultiplicity) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (c : Consts) (M : ℝ)
    (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (i : W.Fam) (Vs₀ : Finset B.V)
    (F₀ : (∀ v : Vs₀, grp W.n (B.split v.1)) → ℂ) (hF₀ : BoundedMeasurable F₀) :
    Tendsto (fun t : ℕ => ∫ y, F₀ y * ∏ v : Vs₀, LocalGroupFactor W i v.1 (part 0 (t : ℝ) a) (y v)
        ∂Measure.pi (fun v : Vs₀ => W.hμ v.1)) atTop
      (𝓝 (∫ y, F₀ y * ∏ v : Vs₀, LocalGroupFactor W i v.1 a (y v) ∂Measure.pi (fun v : Vs₀ => W.hμ v.1))) := by
  haveI : ∀ v : Vs₀, IsProbabilityMeasure (W.hμ v.1) := fun v => hp v.1
  obtain ⟨C₀, hC₀⟩ := hF₀.2
  refine tendsto_integral_of_dominated_convergence (fun _ => C₀ * ∏ v : Vs₀, Real.exp (Cv W a v.1 M))
    (fun t => ?_) (integrable_const _) (fun t => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · exact (hF₀.1.mul (Finset.measurable_prod _ fun v _ =>
      (BM_localGroupFactor W i v.1 _ _ (part_zero hA (t : ℝ) a)).1.comp (measurable_pi_apply v))).aestronglyMeasurable
  · rw [norm_mul, norm_prod]
    exact mul_le_mul (hC₀ y) (Finset.prod_le_prod₀ (fun v _ => norm_nonneg _)
      fun v _ => localGroupFactor_le W hA c M a ha i v.1 _ (part_le _ a) (y v)) (Finset.prod_nonneg fun v _ => norm_nonneg _)
      ((norm_nonneg _).trans (hC₀ y))
  · exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun v _ => localGroupFactor_tendsto W hA c M a ha i v.1 (y v))

end ArtinGaloisProofs.hCS
