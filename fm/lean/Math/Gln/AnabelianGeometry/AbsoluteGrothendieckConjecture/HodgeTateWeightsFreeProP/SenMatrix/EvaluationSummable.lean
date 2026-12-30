import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem tendsto_uncurry_cofinite_of_degree_bound {h : ℕ} {X : Type} {w : X → ℂ_[p]}
    (hw : Tendsto w cofinite (𝓝 0)) (d : X → ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (G : (Fin h →₀ ℕ) → X → ℂ_[p]) (hG : ∀ L x, ‖G L x‖ ≤ ‖w x‖ * ρ ^ (L.degree - d x))
    (hG0 : ∀ L x, L.degree < d x → G L x = 0) :
    Tendsto (Function.uncurry G) cofinite (𝓝 0) := by
  classical
  obtain ⟨C, hC0, hC⟩ := AbsoluteGrothendieck.SenDataFromTilt.Claim.c0_bdd (p := p) (v := w) hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hpow) ε hε)
  have hS1 : {x | ¬ ‖w x‖ < ε}.Finite := by
    simpa only [dist_zero_right] using eventually_cofinite.1 (Metric.tendsto_nhds.1 hw ε hε)
  set D : ℕ := hS1.toFinset.sup d + N with hD
  refine eventually_cofinite.2 (Set.Finite.subset (Finset.finite_toSet
    (exponentBoxIic (m := h) D ×ˢ hS1.toFinset)) ?_)
  rintro ⟨L, x⟩ hy
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt, Function.uncurry_apply_pair] at hy
  have hdx : d x ≤ L.degree := by
    by_contra hlt
    rw [hG0 L x (lt_of_not_ge hlt), norm_zero] at hy
    exact absurd hy (not_le.2 hε)
  have hρk : ρ ^ (L.degree - d x) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have hb := hG L x
  have hxS : x ∈ hS1.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt]
    exact hy.trans (hb.trans (mul_le_of_le_one_right (norm_nonneg _) hρk))
  have hkN : L.degree - d x < N := by
    by_contra hge
    have h1 := hN (L.degree - d x) (le_of_not_gt hge)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have h2 : ‖w x‖ * ρ ^ (L.degree - d x) ≤ C * ρ ^ (L.degree - d x) :=
      mul_le_mul_of_nonneg_right (hC x) (by positivity)
    exact absurd (hy.trans (hb.trans h2)) (not_le.2 h1)
  have hLD : L.degree ≤ D := by
    have := Finset.le_sup (f := d) hxS
    omega
  rw [Finset.coe_product, Set.mem_prod]
  exact ⟨mem_exponentBoxIic_of_degree_le hLD, hxS⟩

theorem norm_monomial_le_pow_degree {h : ℕ} {z : Fin h → ℂ_[p]} {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hz : ∀ k, ‖z k‖ ≤ ρ)
    (L : Fin h →₀ ℕ) : ‖∏ k, z k ^ L k‖ ≤ ρ ^ L.degree := by
  rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz k) _

def doubleSeriesTerm {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (c : ℂ_[p]) (z : Fin h → ℂ_[p])
    (σ : padicInertiaSubgroup p) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (i : Fin R) (L : Fin h →₀ ℕ)
    (x : Fin R × (Fin h →₀ ℕ)) : ℂ_[p] :=
  (rankOneBaseCp p).ι (twistedSubstEntryCoeff p a U σ i x.1 L x.2) * (∏ k, z k ^ L k) *
    (σ • v x * ((σ • c) ^ x.2.degree)⁻¹)

theorem doubleSeriesTerm_summable {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) {c : ℂ_[p]} {z : Fin h → ℂ_[p]}
    (σ : padicInertiaSubgroup p) {v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]} (hv : tendstoZeroCofinite p v) (i : Fin R)
    (hc : c ≠ 0) (hc1 : ‖c‖ < 1) (hz : ∀ k, ‖z k‖ ≤ ‖c‖) :
    Summable (Function.uncurry (doubleSeriesTerm a U c z σ v i)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine tendsto_uncurry_cofinite_of_degree_bound (w := v) hv (fun x => x.2.degree) (norm_nonneg c) hc1 _ ?_ ?_
  · intro L x
    by_cases hlt : L.degree < x.2.degree
    · rw [doubleSeriesTerm, twistedSubstEntryCoeff_lt a U σ i x.1 hlt]
      simp only [map_zero, zero_mul, norm_zero]
      positivity
    · push Not at hlt
      rw [doubleSeriesTerm, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, AbsoluteGrothendieck.SenDataFromTilt.Claim.norm_baseGaloisGroup_smul,
        AbsoluteGrothendieck.SenDataFromTilt.Claim.norm_baseGaloisGroup_smul, pow_sub₀ _ hcpos.ne' hlt]
      have h1 := norm_rankOneBaseCp_iota_le_one (p := p) (twistedSubstEntryCoeff p a U σ i x.1 L x.2)
      have h2 := norm_monomial_le_pow_degree (norm_nonneg c) hz L
      have h3 : 0 ≤ ‖v x‖ * (‖c‖ ^ x.2.degree)⁻¹ := by positivity
      calc ‖(rankOneBaseCp p).ι (twistedSubstEntryCoeff p a U σ i x.1 L x.2)‖ * ‖∏ k, z k ^ L k‖ *
            (‖v x‖ * (‖c‖ ^ x.2.degree)⁻¹)
          ≤ 1 * ‖c‖ ^ L.degree * (‖v x‖ * (‖c‖ ^ x.2.degree)⁻¹) := by
            gcongr
        _ = ‖v x‖ * (‖c‖ ^ L.degree * (‖c‖ ^ x.2.degree)⁻¹) := by ring
  · intro L x hlt
    rw [doubleSeriesTerm, twistedSubstEntryCoeff_lt a U σ i x.1 hlt]
    simp only [map_zero, zero_mul]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
