import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Twist

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem norm_padicLogSeq_succ_sub_le (hp : p ≠ 2) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖padicLogSeq x (k + 1) - padicLogSeq x k‖ ≤ ‖x - 1‖ ^ 2 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  have hpc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set v := x ^ (p ^ k) - 1 with hvdef
  have hvn : ‖v‖ = ‖x - 1‖ * (p : ℝ)⁻¹ ^ k := norm_pow_prime_pow_sub_one₂ hp x hx k
  have hv : ‖v‖ ≤ (p : ℝ)⁻¹ := by
    rw [hvn]
    calc ‖x - 1‖ * (p : ℝ)⁻¹ ^ k ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul hx (pow_le_one₀ hr0.le hr1) (by positivity) hr0.le
      _ = (p : ℝ)⁻¹ := mul_one _
  have e1 : x ^ (p ^ (k + 1)) = (1 + v) ^ p := by
    rw [hvdef, pow_succ, pow_mul]; ring
  have e : padicLogSeq x (k + 1) - padicLogSeq x k =
      ((p : ℂ_[p]) ^ (k + 1))⁻¹ * ((1 + v) ^ p - 1 - (p : ℂ_[p]) * v) := by
    rw [padicLogSeq, padicLogSeq, e1, ← hvdef]
    field_simp
    ring
  rw [e, norm_mul, padicComplex_norm_inv_prime_pow]
  have hw := norm_one_add_pow_prime_sub_le hp v hv
  calc ((p : ℝ)⁻¹ ^ (k + 1))⁻¹ * ‖(1 + v) ^ p - 1 - (p : ℂ_[p]) * v‖
      ≤ ((p : ℝ)⁻¹ ^ (k + 1))⁻¹ * (‖v‖ ^ 2 * (p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = ‖x - 1‖ ^ 2 * (p : ℝ)⁻¹ ^ k := by
        have key : ∀ r T : ℝ, r ≠ 0 → (r ^ (k + 1))⁻¹ * ((T * r ^ k) ^ 2 * r) = T ^ 2 * r ^ k := by
          intro r T hr; field_simp; ring
        rw [hvn]; exact key _ _ hr0.ne'
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1)

theorem norm_padicLogLimit_sub_le_sq (hp : p ≠ 2) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖padicLogLimit p x - (x - 1)‖ ≤ ‖x - 1‖ ^ 2 := by
  refine le_of_tendsto' ((tendsto_padicLogSeq hp x hx).sub_const (x - 1)).norm fun k => ?_
  induction k with
  | zero => simp [padicLogSeq]
  | succ k ih =>
    rw [← sub_add_sub_cancel _ (padicLogSeq x k)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_padicLogSeq_succ_sub_le p hp x hx k) ih)

theorem hasDerivAt_padicLogLimit_one (hp : p ≠ 2) : HasDerivAt (padicLogLimit p) 1 1 := by
  have hr0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (1 : ℂ_[p]) (lt_min hc hr0)] with x hx
  rw [mem_closedBall_iff_norm, le_min_iff] at hx
  rw [padicLogLimit_one hp, sub_zero, smul_eq_mul, mul_one]
  refine (norm_padicLogLimit_sub_le_sq p hp x hx.2).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)

theorem padicLogLimit_cyclotomicChar_mem_padicInt (hp : p ≠ 2) (σ : padicInertiaSubgroup p) (hx : ‖cyclotomicCharCp p σ - 1‖ ≤ (p : ℝ)⁻¹) :
    ∃ z : ℤ_[p], padicIntToComplexPadic p z = padicLogLimit p (cyclotomicCharCp p σ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hc := (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range
  obtain ⟨q, hq⟩ := hc.mem_of_tendsto (tendsto_padicLogSeq hp _ hx) (Eventually.of_forall fun k =>
    ⟨((p : ℚ_[p]) ^ k)⁻¹ * ((((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ^ (p ^ k) - 1), by
      rw [map_mul, map_inv₀, map_pow, map_natCast, map_sub, map_pow, map_one]; rfl⟩)
  have h1 : ‖q‖ ≤ 1 := by
    rw [← norm_algebraMap' ℂ_[p] q, hq, norm_padicLogLimit_eq hp _ hx]
    exact hx.trans (inv_le_one_of_one_le₀ hp1)
  exact ⟨⟨q, h1⟩, hq⟩

theorem cyclotomicCharCp_mul (σ τ : padicInertiaSubgroup p) : cyclotomicCharCp p (σ * τ) = cyclotomicCharCp p σ * cyclotomicCharCp p τ := by
  simp [cyclotomicCharCp]

theorem exists_subgroup_additive_log_cyclotomicChar (hp : p ≠ 2) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∃ (H2 : Subgroup (padicInertiaSubgroup p)) (l : padicInertiaSubgroup p → ℤ_[p]), IsOpen (H2 : Set (padicInertiaSubgroup p)) ∧ H2 ≤ H ∧
      (∀ σ ∈ H2, padicIntToComplexPadic p (l σ) = padicLogLimit p (cyclotomicCharCp p σ)) ∧
      (∀ σ ∈ H2, ∀ τ ∈ H2, l (σ * τ) = l σ + l τ) ∧
      ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H2 → (p : ℤ_[p]) ^ k ∣ l σ := by
  classical
  choose! l hl using padicLogLimit_cyclotomicChar_mem_padicInt p hp
  refine ⟨discSubgroup H (cyclotomicCharCp p) (fun σ _ τ _ => cyclotomicCharCp_mul p σ τ) (chiC_one p), l,
    discSubgroup_open H hH _ _ _ (chiC_cont p).continuousOn, fun σ hσ => hσ.1, fun σ hσ => hl σ hσ.2,
    fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · have h1 : ‖cyclotomicCharCp p (σ * τ) - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [cyclotomicCharCp_mul]; exact norm_mul_sub_one_le_inv_prime hσ.2 hτ.2
    rw [← sub_eq_zero, ← norm_eq_zero, ← AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_eq_zero, map_sub, map_add, sub_eq_zero]
    refine (hl _ h1).trans ?_
    rw [cyclotomicCharCp_mul, padicLogLimit_mul hp _ _ hσ.2 hτ.2, ← hl σ hσ.2, ← hl τ hτ.2]
  · have hb : Metric.closedBall (1 : ℂ_[p]) ((p : ℝ) ^ (-(k : ℤ))) ∈ 𝓝 (cyclotomicCharCp p 1) := by
      rw [chiC_one]
      exact Metric.closedBall_mem_nhds _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    filter_upwards [(chiC_cont p).tendsto 1 hb] with σ hσ hm
    rw [Set.mem_preimage, mem_closedBall_iff_norm, ← norm_padicLogLimit_eq hp _ hm.2, ← hl σ hm.2,
      AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe] at hσ
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 hσ)

end
end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
