import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogCyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.LogMul
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Convergence
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def congrOneModPSqSubgroup (H0 : Subgroup (padicInertiaSubgroup p)) (u : padicInertiaSubgroup p → ℤ_[p])
    (hmul : ∀ σ ∈ H0, ∀ τ ∈ H0, u (σ * τ) = u σ * u τ) (hu1 : u 1 = 1) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ H0 ∧ ‖u σ - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσ'⟩ ⟨hτ, hτ'⟩
    refine ⟨H0.mul_mem hσ hτ, ?_⟩
    rw [hmul σ hσ τ hτ]
    have e : u σ * u τ - 1 = (u σ - 1) * u τ + (u τ - 1) := by ring
    rw [e]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ hτ')
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans hσ'
  one_mem' := ⟨H0.one_mem, by simp [hu1]⟩
  inv_mem' := by
    rintro σ ⟨hσ, hσ'⟩
    refine ⟨H0.inv_mem hσ, ?_⟩
    have h1 : u σ * u σ⁻¹ = 1 := by rw [← hmul σ hσ σ⁻¹ (H0.inv_mem hσ), mul_inv_cancel, hu1]
    have e : u σ⁻¹ - 1 = -(u σ⁻¹ * (u σ - 1)) := by linear_combination h1
    rw [e, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hσ'

theorem exists_open_subgroup_eq_one_of_senWeight_zero (hp : p ≠ 2) (hSW : SenWeightRules p) (hWa : HomWeightExistsUnique p) {H0 : Subgroup (padicInertiaSubgroup p)}
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) {u : padicInertiaSubgroup p → ℤ_[p]} (hcont : ContinuousOn u H0)
    (hmul : ∀ σ ∈ H0, ∀ τ ∈ H0, u (σ * τ) = u σ * u τ) (hu1 : u 1 = 1)
    (hS0 : HasSenWeight p (fun σ => padicLogSeries p (padicIntToComplexPadic p (u σ))) 0) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ ∈ H, u σ = 1 := by
  classical
  set G := congrOneModPSqSubgroup H0 u hmul hu1 with hG
  have hLN : padicLogNormEq p := LogNorm_thm
  have hLM : padicLogMul p := LogMul_thm
  have hGo : IsOpen (G : Set (padicInertiaSubgroup p)) := by
    have : (G : Set (padicInertiaSubgroup p)) = (H0 : Set _) ∩ u ⁻¹' Metric.closedBall 1 (((p : ℝ)⁻¹) ^ 2) := by
      ext σ
      simp [G, congrOneModPSqSubgroup, Metric.mem_closedBall, dist_eq_norm]
    rw [this]
    exact hcont.isOpen_inter_preimage hH0 (IsUltrametricDist.isOpen_closedBall _
      (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero))))
  have hz : ∀ σ, ∃ z : ℤ_[p], ‖u σ - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2 →
      (padicIntToPadicComplex p z = padicLogPadicComplex p (padicIntToPadicComplex p (u σ)) ∧ ‖z‖ = ‖u σ - 1‖) := by
    intro σ
    by_cases h : ‖u σ - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2
    · obtain ⟨z, hz⟩ := log_iota p hLN (u σ) h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hz
  have hzadd : ∀ σ ∈ G, ∀ τ ∈ G, z (σ * τ) = z σ + z τ := by
    intro σ hσ τ hτ
    apply padicIntToCp_injective p
    rw [padicIntToCp_add, (hz _ (G.mul_mem hσ hτ).2).1, (hz σ hσ.2).1, (hz τ hτ.2).1,
      hmul σ hσ.1 τ hτ.1, padicIntToCp_mul]
    exact hLM _ _ (norm_sub_one_lt_one_of_le_inv_sq p (norm_padicIntToCp_sub_one_le_inv_sq p hσ.2)) (norm_sub_one_lt_one_of_le_inv_sq p (norm_padicIntToCp_sub_one_le_inv_sq p hτ.2))
  have hunit : ∀ τ ∈ G, ‖u τ‖ = 1 := by
    intro τ hτ
    have hlt : ‖u τ - 1‖ < 1 := lt_of_le_of_lt hτ.2 (pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)) two_ne_zero)
    have h1 := PadicInt.nonarchimedean (u τ) (-(u τ - 1))
    rw [norm_neg, show u τ + -(u τ - 1) = 1 by ring, norm_one] at h1
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    rcases le_max_iff.mp h1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hlt)
  have hdist : ∀ σ ∈ G, ∀ τ ∈ G, ‖z σ - z τ‖ = ‖u σ - u τ‖ := by
    intro σ hσ τ hτ
    have hm : σ * τ⁻¹ ∈ G := G.mul_mem hσ (G.inv_mem hτ)
    have h1 : z σ = z (σ * τ⁻¹) + z τ := by
      conv_lhs => rw [← inv_mul_cancel_right σ τ]
      exact hzadd _ hm _ hτ
    have h2 : u σ - u τ = (u (σ * τ⁻¹) - 1) * u τ := by
      rw [sub_mul, one_mul, ← hmul _ hm.1 _ hτ.1, inv_mul_cancel_right]
    rw [h1, add_sub_cancel_right, (hz _ hm.2).2, h2, norm_mul, hunit τ hτ, mul_one]
  have hzc : ContinuousOn z G := by
    intro b hb
    have hu : Tendsto u (𝓝[(G : Set (padicInertiaSubgroup p))] b) (𝓝 (u b)) := (hcont b hb.1).mono fun σ h => h.1
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hu).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hdist a ha b hb).symm
  have hla : HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (z σ : ℚ_[p])) 0 :=
    (hSW hp).2.2.1 _ _ 0 G hGo (fun σ hσ => by rw [← padicIntToCp_eq_algebraMap, (hz σ hσ.2).1]) hS0
  have h0 := ((hWa hp) G (fun σ => (z σ : ℚ_[p])) hGo (continuous_subtype_val.comp_continuousOn hzc)
    (fun σ hσ τ hτ => by simp only [hzadd σ hσ τ hτ, PadicInt.coe_add])).2.2 hla
  refine ⟨G, hGo, fun σ hσ => hσ.1, fun σ hσ => ?_⟩
  have hz0 : z σ = 0 := PadicInt.coe_eq_zero.mp (h0 σ hσ)
  have h2 := (hz σ hσ.2).2
  rw [hz0, norm_zero] at h2
  exact sub_eq_zero.mp (norm_eq_zero.mp h2.symm)

end
end AbsoluteGrothendieck.DeterminantFactorization.De
