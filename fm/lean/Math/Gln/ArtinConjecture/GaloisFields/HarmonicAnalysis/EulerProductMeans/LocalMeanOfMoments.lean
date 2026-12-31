import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.PlaceSummability
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem norm_loc_zs_le_om (hAx : B.toPlaces.HasBoundedNormMultiplicity) (v : B.V) {M ϑ : ℝ} (hM : 0 ≤ M) (hϑ : 0 < ϑ) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2)) (t : ℝ) (z : ℂ) (hz : ‖z‖ = (B.q v : ℝ) ^ (ϑ / 4))
    (p : B.P) : ‖loc v (zs (part 0 t a) z) p‖ ≤ om v M (ϑ / 2) p := by
  unfold loc om
  split_ifs with h
  · have hn : (0 : ℝ) < nm p := lt_of_lt_of_le one_pos (one_le_place_norm hAx p)
    have hb : ‖part 0 t a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2) := by
      unfold part; split_ifs
      · exact ha p
      · simp only [norm_zero]; positivity
    have hpow : ‖z‖ ^ deg p = (nm p : ℝ) ^ (ϑ / 4) := by
      rw [hz, nm, h, Nat.cast_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity)]
      ring_nf
    rw [zs, norm_mul, norm_pow, hpow]
    calc ‖part 0 t a p‖ * (nm p : ℝ) ^ (ϑ / 4) ≤ M * (nm p : ℝ) ^ (-ϑ / 2) * (nm p : ℝ) ^ (ϑ / 4) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = M * (nm p : ℝ) ^ (-(ϑ / 2) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hn]; ring_nf
  · simp

theorem moment_locMean_of_localMeanExpansion [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hn : 4 < ((W.n : ℝ) + 1) * ϑ) (hmom : LocalMeanExpansion W) : LocMean W ϑ := by
  intro M hM
  set U1 : ℝ := M / (2 : ℝ) ^ (-(ϑ / 2) / 4) * (1 - (2 : ℝ) ^ (-(ϑ / 2) / 4))⁻¹ with hU1
  set S : ℝ := Real.exp (U1 * ((W.N : ℝ) + 1) + M * U1 / 2) with hS
  set σ' : ℝ := ((W.n : ℝ) + 1) * ϑ / 4 with hσ'
  have hσ1 : 1 < σ' := by rw [hσ']; linarith
  refine ⟨fun v => (S + 1) * (B.q v : ℝ) ^ (-σ'), fun v => by positivity,
    (place_summable hAx hσ1).mul_left _, fun i t v a ha => ?_⟩
  have hϑ2 : 0 < ϑ / 2 := by linarith
  have hω := summable_om hAx v hM hϑ2
  have hω0 := om_nonneg_of_nonneg v (ϑ := ϑ / 2) hM
  have hq1 : (1 : ℝ) ≤ B.q v := by have := hAx.1 v; exact_mod_cast (show 1 ≤ B.q v by omega)
  set R : ℝ := (B.q v : ℝ) ^ (ϑ / 4) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hq1 (by linarith)
  set F := (part_finite hAx a t).toFinset
  have hF : ∀ p, part 0 (t : ℝ) a p ≠ 0 → p ∈ F := fun p hp => by simpa [F] using hp
  obtain ⟨C, hC⟩ := hmom i v (part 0 t a) F hF
  have hsum : ∑' p, om v M (ϑ / 2) p ≤ U1 := tsum_om_le hAx v hM hϑ2
  have hsq : ∑' p, om v M (ϑ / 2) p * om v M (ϑ / 2) p ≤ M * U1 := by
    calc ∑' p, om v M (ϑ / 2) p * om v M (ϑ / 2) p ≤ ∑' p, M * om v M (ϑ / 2) p :=
          Summable.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_right (majorant_le_const hAx v hM hϑ2 p) (hω0 p))
            (sq_summable hω hω0) (hω.mul_left M)
      _ = M * ∑' p, om v M (ϑ / 2) p := tsum_mul_left
      _ ≤ M * U1 := mul_le_mul_of_nonneg_left hsum hM
  have hSb : ∀ z : ℂ, ‖z‖ = R → ‖phi W i v (part 0 t a) z‖ ≤ S := by
    intro z hz
    have hpt : ∀ h, ‖LocalGroupFactor W i v (zs (part 0 t a) z) h‖ ≤ S := by
      intro h
      unfold LocalGroupFactor
      rw [eulerProduct_eq_exp_eulerProductExponent, Complex.norm_exp, hS]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      refine (Ex_bound W i hω hω0 (om_bar_eq v M (ϑ / 2)) _
        (norm_loc_zs_le_om hAx v hM hϑ a ha t z hz) _).trans ?_
      have hN : (0 : ℝ) ≤ (W.N : ℝ) + 1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hsum hN]
    have := norm_integral_le_of_norm_le_const (μ := W.hμ v) (Eventually.of_forall hpt)
    rwa [probReal_univ, mul_one] at this
  have key := schwarz_n (phi W i v (part 0 t a)) (phi_diff W i v _ F hF) W.n C hC R S hR1 hSb
  have e1 : phi W i v (part 0 t a) 1 = ∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v := by
    have hz1 : zs (part 0 (t : ℝ) a) 1 = part 0 (t : ℝ) a := by funext p; simp [zs]
    unfold phi; rw [hz1]
  rw [← e1]
  refine key.trans (le_of_eq ?_)
  rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  congr 2
  rw [hσ']; push_cast; ring

end ArtinGaloisProofs.FactorizationOverPlaces
