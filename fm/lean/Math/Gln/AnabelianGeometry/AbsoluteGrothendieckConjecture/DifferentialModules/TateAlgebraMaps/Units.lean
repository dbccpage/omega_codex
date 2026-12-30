import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.TateCompleteness

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem tateGaussNorm_mul (s t : T1 K) : nT (s * t) = nT s * nT t :=
  polyradiusGaussNorm_mul (fun _ => one_pos) (phi_res s) (phi_res t)

theorem tateGaussNorm_add_le (s t : T1 K) : nT (s + t) ≤ max (nT s) (nT t) :=
  polyradiusGaussNorm_add_le_max (fun _ => one_pos) (phi_res s) (phi_res t)

theorem tateGaussNorm_one : nT (1 : T1 K) = 1 := by
  rw [← map_one (cT K), tateGaussNorm_const, norm_one]

theorem tateGaussNorm_neg (t : T1 K) : nT (-t) = nT t := by
  rw [← neg_one_mul, tateGaussNorm_mul, ← map_one (cT K), ← map_neg, tateGaussNorm_const, norm_neg, norm_one, one_mul]

theorem tateGaussNorm_sub_le (s t : T1 K) : nT (s - t) ≤ max (nT s) (nT t) := by
  rw [sub_eq_add_neg, ← tateGaussNorm_neg t]; exact tateGaussNorm_add_le _ _

theorem tateGaussNorm_pow (t : T1 K) (n : ℕ) : nT (t ^ n) = nT t ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tateGaussNorm_one]
  | succ n ih => rw [pow_succ, tateGaussNorm_mul, ih, pow_succ]

theorem isUnit_one_sub_of_tateGaussNorm_lt_one [CompleteSpace K] (u : T1 K) (hu : nT u < 1) : IsUnit (1 - u) := by
  have h0 := tateGaussNorm_nonneg u
  let v : ℕ → T1 K := fun n => ∑ k ∈ Finset.range n, u ^ k
  have hv : ∀ n, (1 - u) * v n = 1 - u ^ n := fun n => mul_neg_geom_sum u n
  have h1 : nT (1 - u) ≤ 1 := (tateGaussNorm_sub_le _ _).trans (max_le tateGaussNorm_one.le hu.le)
  have h2 : 1 ≤ nT (1 - u) := by
    have := tateGaussNorm_add_le (1 - u) u
    rw [sub_add_cancel, tateGaussNorm_one] at this
    exact (le_max_iff.1 this).resolve_right (not_le.2 hu)
  have hN : ∀ ε > 0, ∃ N, ∀ p ≥ N, nT (u ^ p) ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hu
    exact ⟨N, fun p hp => by rw [tateGaussNorm_pow]; exact (pow_le_pow_of_le_one h0 hu.le hp).trans hN.le⟩
  obtain ⟨w, hw, hc⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.tateGaussNormComplete_thm K 1 (fun n => (v n : MvPowerSeries (Fin 1) K))
    (fun n => phi_res _) fun ε hε => by
      obtain ⟨N, hN⟩ := hN ε hε
      refine ⟨N, fun p hp q hq => ?_⟩
      change nT (v p - v q) ≤ ε
      have e : (1 - u) * (v p - v q) = u ^ q - u ^ p := by rw [mul_sub, hv, hv]; ring
      have h3 := (tateGaussNorm_sub_le (u ^ q) (u ^ p)).trans (max_le (hN q hq) (hN p hp))
      rw [← e, tateGaussNorm_mul, le_antisymm h1 h2, one_mul] at h3
      exact h3
  let W : T1 K := ⟨w, hw⟩
  refine IsUnit.of_mul_eq_one (b := W) (sub_eq_zero.1 (Subtype.ext ?_))
  refine (polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) (phi_res _)).1 (le_antisymm ?_ (tateGaussNorm_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := hN ε hε
  obtain ⟨M, hM⟩ := hc ε hε
  have h3 : nT (v (max N M) - W) ≤ ε := hM _ (le_max_right _ _)
  have e : (1 - u) * W - 1 = -(u ^ max N M) - (1 - u) * (v (max N M) - W) := by rw [mul_sub, hv]; ring
  change nT ((1 - u) * W - 1) ≤ _
  rw [e, zero_add]
  refine (tateGaussNorm_sub_le _ _).trans (max_le ?_ ?_)
  · rw [tateGaussNorm_neg]; exact hN _ (le_max_left _ _)
  · rwa [tateGaussNorm_mul, le_antisymm h1 h2, one_mul]

theorem phi_unit [CompleteSpace K] (t : T1 K) (h : nT (t - cT K (z0 K t)) < ‖z0 K t‖) : IsUnit t := by
  have hp : 0 < ‖z0 K t‖ := (tateGaussNorm_nonneg _).trans_lt h
  have ha : z0 K t ≠ 0 := norm_pos_iff.1 hp
  have h1 := isUnit_one_sub_of_tateGaussNorm_lt_one (-(cT K (z0 K t)⁻¹ * (t - cT K (z0 K t)))) (by
    rw [tateGaussNorm_neg, tateGaussNorm_mul, tateGaussNorm_const, norm_inv]; exact (inv_mul_lt_one₀ hp).2 h)
  rw [mul_sub, ← map_mul, inv_mul_cancel₀ ha, map_one, sub_neg_eq_add, add_sub_cancel] at h1
  exact isUnit_of_mul_isUnit_right h1

end
end AbsoluteGrothendieck.DifferentialModuleFamily
