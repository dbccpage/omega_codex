import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.WeightExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.Coboundary

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_senWeight_of_continuous_additive_atEveryPrime (hp : 2 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (la : padicInertiaSubgroup p → ℚ_[p])
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hc : ContinuousOn la H)
    (hadd : ∀ σ ∈ H, ∀ τ ∈ H, la (σ * τ) = la σ + la τ) :
    ∃ w : ℂ_[p], HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w := by
  set K := integralValueSubgroup H la hadd with hK
  set H1 := K ⊓ cyclotomicKerModPow p 2 with hH1
  have hH1o : IsOpen (H1 : Set (padicInertiaSubgroup p)) := (isOpen_integralValueSubgroup H la hadd hH hc).inter (cyclotomicKerModPow_open 2)
  have hLN := LogNorm_thm (p := p)
  have hLM := LogMul_thm (p := p)
  set l := logCyclotomicInt p hLN with hl
  have hG : ∀ σ ∈ H1, ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun σ hσ => norm_cyclotomicChar_sub_one_le_sq hσ.2
  have hg : ∀ σ ∈ H1, ∀ τ ∈ H1, integralTruncation la (σ * τ) = integralTruncation la σ + integralTruncation la τ := by
    intro σ hσ τ hτ
    apply PadicInt.ext
    rw [PadicInt.coe_add, g_coe la (K.mul_mem hσ.1 hτ.1).2, g_coe la hσ.1.2,
      g_coe la hτ.1.2]
    exact hadd σ hσ.1.1 τ hτ.1.1
  have hla0 : Tendsto la (𝓝 1) (𝓝 0) := by
    have h := (hc.continuousAt (hH.mem_nhds H.one_mem)).tendsto
    rwa [additive_on_subgroup_map_one hadd] at h
  have hgc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H1 → (p : ℤ_[p]) ^ k ∣ integralTruncation la σ := by
    intro k
    filter_upwards [hla0 (Metric.closedBall_mem_nhds 0 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _ : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ))))]
      with σ hb hσ
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hb
    apply pow_dvd_of_norm_le
    rw [PadicInt.norm_def, g_coe la hσ.1.2]
    exact hb
  have hχ1 : Tendsto (fun σ : padicInertiaSubgroup p => inertiaCyclotomicCharVal p σ) (𝓝 1) (𝓝 1) := by
    have h := ((inertiaCyclotomicChar_cont (p := p)).tendsto (1 : padicInertiaSubgroup p))
    simpa using h
  have hlc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H1 → (p : ℤ_[p]) ^ k ∣ l σ := by
    intro k
    filter_upwards [hχ1 (Metric.closedBall_mem_nhds 1 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _ : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ))))]
      with σ hb hσ
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hb
    apply pow_dvd_of_norm_le
    rw [hl, (logCyclotomicInt_spec p hLN (hG σ hσ)).2]
    exact hb
  have hlog : ∀ σ ∈ H1, padicIntToComplexPadic p (l σ) = padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) :=
    fun σ hσ => (logCyclotomicInt_spec p hLN (hG σ hσ)).1
  obtain ⟨H', w, v, hH'o, hH'H, hrel⟩ := exists_sub_mul_log_cyclotomic_eq_coboundary_atEveryPrime hp H1 hH1o (integralTruncation la) l hg
    (fun σ hσ τ hτ => logCyclotomicInt_add p hLN hLM hG hσ hτ) hgc hlc hlog
  refine ⟨w, H', v, hH'o, fun σ hσ => ?_⟩
  have e := hrel σ hσ
  rw [padicIntToComplexPadic_eq_algebraMap_of_norm_le_one la (hH'H hσ).1.2] at e
  exact e

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
