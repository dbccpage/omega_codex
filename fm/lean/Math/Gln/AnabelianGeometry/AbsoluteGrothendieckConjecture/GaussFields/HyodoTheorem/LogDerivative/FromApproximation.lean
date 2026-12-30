import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem prime_rpow_neg_natCast_eq_inv_pow (k : ℕ) : (p : ℝ) ^ (-(k : ℝ)) = (p : ℝ)⁻¹ ^ k := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_pow]

theorem kummerLogDerivCoboundary_of_approx [CompleteSpace CC] (S : gaussFieldSetting p CC) (hAx : axLemmaBaseField S)
    (hA : kummerLogDerivApproxAt S) : kummerLogDerivCoboundaryAt S := by
  intro ε r κ D f rf κf hK hD hf hf0 hrf hκf
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  choose u hu using hA ε r κ D f rf κf hK hD hf hf0 hrf hκf
  have hdiff : ∀ k (σ : isometricAutFixing S.FF), ‖σ.1 (u (k + 1) - u k) - (u (k + 1) - u k)‖ ≤
      (p : ℝ) ^ (-(k : ℝ)) := by
    intro k σ
    have h1 := hu (k + 1) σ
    have h2 := hu k σ
    have hle : (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-(k : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      push_cast; linarith
    have e : σ.1 (u (k + 1) - u k) - (u (k + 1) - u k) =
        (S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) - (σ.1 (u k) - u k)) - (S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) - (σ.1 (u (k + 1)) - u (k + 1))) := by
      rw [map_sub]; ring
    rw [e]
    exact norm_sub_le_of_le_of_le_ultrametric h2 (h1.trans hle)
  choose a ha using fun k => hAx (u (k + 1) - u k) _ (hdiff k)
  set v : ℕ → CC := fun k => u k - ∑ j ∈ Finset.range k, a j with hv
  have hvd : ∀ k, dist (v k) (v (k + 1)) ≤ (p : ℝ) ^ 2 * (p : ℝ)⁻¹ ^ k := by
    intro k
    rw [dist_comm, dist_eq_norm]
    have e : v (k + 1) - v k = u (k + 1) - u k - a k := by
      simp only [hv, Finset.sum_range_succ]; ring
    rw [e, ← prime_rpow_neg_natCast_eq_inv_pow]
    exact (ha k).2
  have hcs : CauchySeq v := cauchySeq_of_le_geometric _ _ (inv_lt_one_of_one_lt₀ hp1) hvd
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨w, fun σ => ?_⟩
  have hdv : ∀ k, σ.1 (v k) - v k = σ.1 (u k) - u k := by
    intro k
    simp only [hv, map_sub, map_sum]
    have : ∑ j ∈ Finset.range k, σ.1 (a j) = ∑ j ∈ Finset.range k, a j :=
      Finset.sum_congr rfl fun j _ => isometricAutFixing_fix σ (ha j).1
    rw [this]; ring
  have hlim : Filter.Tendsto (fun k => S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) - (σ.1 (v k) - v k)) Filter.atTop
      (nhds (S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) - (σ.1 w - w))) :=
    tendsto_const_nhds.sub (((isometricAutFixing_cont σ).tendsto w).comp hw |>.sub hw)
  have hzero : Filter.Tendsto (fun k => S.zp (κf σ) - ∑ i, (D i f / f) * S.zp (κ i σ) - (σ.1 (v k) - v k)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => (p : ℝ)⁻¹ ^ k) (fun k => norm_nonneg _) (fun k => ?_) ?_
    · rw [hdv k, ← prime_rpow_neg_natCast_eq_inv_pow]
      exact hu k σ
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hp0.le) (inv_lt_one_of_one_lt₀ hp1)
  have := tendsto_nhds_unique hlim hzero
  rw [sub_eq_zero] at this
  exact this

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
