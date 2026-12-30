import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Limits.Part00

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem tendsto_zero_of_norm_le_prime_rpow {u : ℕ → CC} {c : ℝ} (hu : ∀ k, ‖u k‖ ≤ (p : ℝ) ^ (c - k)) :
    Filter.Tendsto u Filter.atTop (nhds 0) :=
  squeeze_zero_norm hu (tendsto_prime_rpow_sub_natCast_zero c)

theorem logDerivLimitLinearRelation_thm_at (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) :
    logDerivLimitLinearRelationAt S ε r κ D P f rf ka w := by
  intro hS hd la hla hM2 j
  obtain ⟨c, hB⟩ := exists_kummerIndependenceAt hS
  have hK := hS.1
  have hD := hS.2.1
  have hf : ∀ i k, f i k ∈ S.FF := fun i k => (hd.1 i k).1
  have hbm : ∀ i, gaussLinearCombination S w i ∈ S.FF := gaussLinearCombination_mem S fun a i => (hd.2 a i).1
  have hbl : ∀ i, ‖gaussLinearCombination S w i‖ ≤ 1 := gaussLinearCombination_le S fun a i => (hd.2 a i).2
  have hbound : ∀ k, ‖∑ i, gaussLinearCombination S w i * logDerivApproximant D f i k j‖ ≤ (p : ℝ) ^ (c - k) := by
    intro k
    obtain ⟨x', hx'⟩ := hM2 k
    choose u hu using fun i => zp_sub_sum_logDerivApproximant_eq_coboundary hS hd i k
    refine hB ε r κ hK (fun j => ∑ i, gaussLinearCombination S w i * logDerivApproximant D f i k j)
      (x' - ∑ i, gaussLinearCombination S w i * u i) k
      (fun j => S.FF.sum_mem fun i _ => S.FF.mul_mem (hbm i) (logDerivApproximant_mem hD hf i k j)) ?_ j
    intro σ
    have hσ : σ.1 (x' - ∑ i, gaussLinearCombination S w i * u i) = σ.1 x' - ∑ i, gaussLinearCombination S w i * σ.1 (u i) := by
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, isometricAutFixing_fix σ (hbm i)]
    have hswap : ∑ j, (∑ i, gaussLinearCombination S w i * logDerivApproximant D f i k j) * S.zp (κ j σ) =
        ∑ i, gaussLinearCombination S w i * ∑ j, logDerivApproximant D f i k j * S.zp (κ j σ) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hL : ∀ i, ∑ j, logDerivApproximant D f i k j * S.zp (κ j σ) =
        S.zp (ka i k σ) - (σ.1 (u i) - u i) := fun i => by linear_combination -(hu i σ)
    have heq : ∑ j, (∑ i, gaussLinearCombination S w i * logDerivApproximant D f i k j) * S.zp (κ j σ) -
        (σ.1 (x' - ∑ i, gaussLinearCombination S w i * u i) - (x' - ∑ i, gaussLinearCombination S w i * u i)) =
        (∑ i, gaussLinearCombination S w i * S.zp (P i σ) - (σ.1 x' - x')) +
          ∑ i, gaussLinearCombination S w i * (S.zp (ka i k σ) - S.zp (P i σ)) := by
      rw [hswap, hσ]
      simp only [hL, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [heq]
    refine nonarch_norm_add_le_bound (hx' σ) (nonarch_norm_sum_le_bound _ _ (zero_le_prime_rpow_neg k) fun i _ => ?_)
    exact norm_mul_le_bound_of_le_one (hbl i) (norm_zp_sub_le_of_toZModPow_eq S k ((hd.1 i k).2.2.2.2 σ).symm) (zero_le_prime_rpow_neg k)
  have t1 : Filter.Tendsto (fun k => ∑ i, gaussLinearCombination S w i * logDerivApproximant D f i k j) Filter.atTop
      (nhds (∑ i, gaussLinearCombination S w i * la i j)) :=
    tendsto_finsetSum _ fun i _ => (hla i j).const_mul _
  exact tendsto_nhds_unique t1 (tendsto_zero_of_norm_le_prime_rpow hbound)

theorem logDerivLimitLinearRelation_thm : logDerivLimitLinearRelation := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w
  exact logDerivLimitLinearRelation_thm_at S ε r κ D P f rf ka w

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
