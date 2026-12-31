import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.SenExponential.CyclotomicLogarithm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hasDerivAt_padicLogLimit_one_atEveryPrime (hp : 2 ≤ p) : HasDerivAt (padicLogLimit p) 1 1 := by
  have hr0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (1 : ℂ_[p]) (lt_min (mul_pos hc hr0) hr0)] with x hx
  rw [mem_closedBall_iff_norm, le_min_iff] at hx
  rw [show padicLogLimit p 1 = 0 by simpa using norm_padicLogLimit_le_norm_sub_one (1 : ℂ_[p]) (by simp), sub_zero, smul_eq_mul, mul_one]
  exact (norm_padicLogLimit_sub_linear_term_le x hx.2).trans (prime_mul_sq_le_mul_of_le_mul_inv_prime (norm_nonneg _) hx.1)

theorem padicLogLimit_cyclotomicChar_mem_padicInt_atEveryPrime (hp : 2 ≤ p) (σ : padicInertiaSubgroup p) (hx : ‖cyclotomicCharCp p σ - 1‖ ≤ (p : ℝ)⁻¹) :
    ∃ z : ℤ_[p], padicIntToComplexPadic p z = padicLogLimit p (cyclotomicCharCp p σ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hc := (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range
  obtain ⟨q, hq⟩ := hc.mem_of_tendsto (tendsto_padicLogSeq_atEveryPrime (Fact.out : p.Prime).two_le _ hx) (Eventually.of_forall fun k =>
    ⟨((p : ℚ_[p]) ^ k)⁻¹ * ((((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ^ (p ^ k) - 1), by
      rw [map_mul, map_inv₀, map_pow, map_natCast, map_sub, map_pow, map_one]; rfl⟩)
  have h1 : ‖q‖ ≤ 1 := by
    rw [← norm_algebraMap' ℂ_[p] q, hq]
    exact (norm_padicLogLimit_le_norm_sub_one _ hx).trans (hx.trans (inv_le_one_of_one_le₀ hp1))
  exact ⟨⟨q, h1⟩, hq⟩

theorem exists_subgroup_additive_log_cyclotomicChar_atEveryPrime (hp : 2 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∃ (H2 : Subgroup (padicInertiaSubgroup p)) (l : padicInertiaSubgroup p → ℤ_[p]), IsOpen (H2 : Set (padicInertiaSubgroup p)) ∧ H2 ≤ H ∧
      (∀ σ ∈ H2, padicIntToComplexPadic p (l σ) = padicLogLimit p (cyclotomicCharCp p σ)) ∧
      (∀ σ ∈ H2, ∀ τ ∈ H2, l (σ * τ) = l σ + l τ) ∧
      ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H2 → (p : ℤ_[p]) ^ k ∣ l σ := by
  classical
  choose! l hl using padicLogLimit_cyclotomicChar_mem_padicInt_atEveryPrime p hp
  refine ⟨discSubgroup H (cyclotomicCharCp p) (fun σ _ τ _ => cyclotomicCharCp_mul p σ τ) (chiC_one p), l,
    discSubgroup_open H hH _ _ _ (chiC_cont p).continuousOn, fun σ hσ => hσ.1, fun σ hσ => hl σ hσ.2,
    fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · have h1 : ‖cyclotomicCharCp p (σ * τ) - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [cyclotomicCharCp_mul]; exact norm_mul_sub_one_le_inv_prime hσ.2 hτ.2
    rw [← sub_eq_zero, ← norm_eq_zero, ← AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_eq_zero, map_sub, map_add, sub_eq_zero]
    refine (hl _ h1).trans ?_
    rw [cyclotomicCharCp_mul, padicLogLimit_mul_atEveryPrime hp _ _ hσ.2 hτ.2, ← hl σ hσ.2, ← hl τ hτ.2]
  · have hb : Metric.closedBall (1 : ℂ_[p]) ((p : ℝ) ^ (-(k : ℤ))) ∈ 𝓝 (cyclotomicCharCp p 1) := by
      rw [chiC_one]
      exact Metric.closedBall_mem_nhds _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    filter_upwards [(chiC_cont p).tendsto 1 hb] with σ hσ hm
    rw [Set.mem_preimage, mem_closedBall_iff_norm] at hσ
    replace hσ := (norm_padicLogLimit_le_norm_sub_one _ hm.2).trans hσ
    rw [← hl σ hm.2,
      AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe] at hσ
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 hσ)

end

end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
