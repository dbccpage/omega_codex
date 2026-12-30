import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.SmallBallStatement
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.ShiftedNormBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.ContourMove
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.RectangleResidue
import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.BlockBound
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem e52_full : ArtinGalois.A6.ShortFunctionEstimate :=
  ArtinGalois.MeanValueTheory.shortFunctionEstimateReduction_holds ArtinGalois.MeanValueTheory.basicEstimates_holds (ArtinGalois.MeanValueTheory.mass_holds ArtinGalois.MeanValueTheory.basicEstimates_holds)
    (ArtinGalois.MeanValueTheory.move_holds ArtinGalois.MeanValueTheory.basicEstimates_holds ArtinGalois.MeanValueTheory.rectRes_holds)


theorem trp_mem_LenK {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (p : B.P) (hp : pl p ∉ W.S) :
    (fun g => W.tracePowerAtPrime i p g) ∈ W.LenK i (nm p) := by
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  have hmono := (hP.2 i).1
  have hnm : (1 : ℝ) ≤ nm p := by
    have := (((ArtinGalois.MeanValueTheory.basicEstimates_holds).1.1 B.toPlaces hW.pl).1 p).2.2.2
    exact_mod_cast (by omega : 1 ≤ nm p)
  have hdeg : (Real.sqrt (deg p) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
    exact_mod_cast p.1.2.2.pos.ne'
  have e : (fun g => W.tracePowerAtPrime i p g) = (Real.sqrt (deg p) : ℂ) • (fun g => W.x i p g) + (mu p) • (fun _ => (1 : ℂ)) := by
    funext g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    unfold TowerWithFamilies.x
    field_simp
    ring
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (x_mem W i p hp))
    (Submodule.smul_mem _ _ (hmono hnm (one_mem W i)))

theorem pow_mem_lenK {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (f : W.K → ℂ) (L : ℝ) (hL : 1 ≤ L)
    (hf : f ∈ W.LenK i L) (k : ℕ) : f ^ k ∈ W.LenK i (L ^ k) := by
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact one_mem W i
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ((hP.2 i).2.2.2.1 _ _ ih).2.2.2.2 L f hf

theorem polynomial_sum_mem_lenK {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (f : W.K → ℂ) (L : ℝ) (hL : 1 ≤ L)
    (hf : f ∈ W.LenK i L) (q : Polynomial ℝ) :
    (fun g => ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) * f g ^ k) ∈ W.LenK i (L ^ q.natDegree) := by
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  have hmono := (hP.2 i).1
  have e : (fun g => ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) * f g ^ k) =
      ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k : ℝ) : ℂ) • (f ^ k) := by
    funext g; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (hmono ?_ (pow_mem_lenK hW i f L hL hf k))
  exact pow_le_pow_right₀ hL (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))


theorem majorant (c' η D : ℝ) (hc : 0 < c') (hη : 0 < η) :
    ∃ q : Polynomial ℝ, ∀ t ∈ Set.Icc (0 : ℝ) D,
      (t ≤ c' ^ 2 → 1 ≤ q.eval t) ∧ 0 ≤ q.eval t ∧ q.eval t ≤ (if t ≤ 4 * c' ^ 2 then 1 else 0) + η := by
  set h : ℝ → ℝ := fun t => max 0 (min 1 ((4 * c' ^ 2 - t) / (3 * c' ^ 2))) with hh
  have hc2 : 0 < 3 * c' ^ 2 := by positivity
  have hcont : Continuous fun t => h t + η / 2 := by
    refine Continuous.add ?_ continuous_const
    exact continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 D (fun t => h t + η / 2) hcont.continuousOn (η / 2)
    (by linarith)
  refine ⟨q, fun t ht => ?_⟩
  have hq' := hq t ht
  rw [abs_lt] at hq'
  have h0 : 0 ≤ h t := le_max_left _ _
  have h1 : h t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine ⟨fun htc => ?_, by linarith, ?_⟩
  · have : h t = 1 := by
      simp only [hh]
      have : 1 ≤ (4 * c' ^ 2 - t) / (3 * c' ^ 2) := by rw [le_div_iff₀ hc2]; linarith
      rw [min_eq_left this, max_eq_right zero_le_one]
    linarith
  · split_ifs with h4
    · linarith
    · have : h t = 0 := by
        simp only [hh]
        have : (4 * c' ^ 2 - t) / (3 * c' ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc2.le
        rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
      linarith

end ArtinGaloisProofs.TraceWeightEstimate
