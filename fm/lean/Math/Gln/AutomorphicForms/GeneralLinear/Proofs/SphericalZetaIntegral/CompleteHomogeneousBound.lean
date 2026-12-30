import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.CompleteSymmetricFunctions

open Filter Complex
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompleteHomogeneousBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.SphericalZetaIntegral

theorem esymm_eq_zero_of_card_lt₆ (β : Multiset ℂ) {i : ℕ} (h : β.card < i) : β.esymm i = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty i h]; simp

theorem esymm_zero_eq_one₅ (β : Multiset ℂ) : β.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem hrec (β : Multiset ℂ) (j : ℕ) : hs (fun i => β.esymm i) β.card (j + 1) =
    ∑ i ∈ Finset.range (j + 1), (-1) ^ i * β.esymm (i + 1) * hs (fun i => β.esymm i) β.card (j - i) := by
  rw [hs, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < β.card
  · rw [if_pos h]
  · rw [if_neg h, esymm_eq_zero_of_card_lt₆ β (by omega)]; simp

theorem rec0 (β : Multiset ℂ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1 + 1), ((-1) ^ i * β.esymm i) * hs (fun i => β.esymm i) β.card (j + 1 - i) = 0 := by
  rw [Finset.sum_range_succ', Nat.sub_zero, hrec, esymm_zero_eq_one₅, pow_zero, one_mul, one_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Nat.add_sub_add_right]; ring

theorem eul_sum (β : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial β X = ∑ i ∈ Finset.range (β.card + 1), ((-1) ^ i * β.esymm i) * X ^ i := by
  by_cases hX : X = 0
  · subst hX
    rw [Finset.sum_range_succ']
    simp [eulerFactorPolynomial, esymm_zero_eq_one₅]
  · have h := congrArg (Polynomial.eval X⁻¹) (Multiset.prod_X_sub_X_eq_sum_esymm β)
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Polynomial.eval_finsetSum] at h
    have e1 : eulerFactorPolynomial β X = X ^ β.card * (β.map (Polynomial.eval X⁻¹ ∘ fun t => Polynomial.X - Polynomial.C t)).prod := by
      have : (fun z : ℂ => 1 - z * X) = fun z => X * (Polynomial.eval X⁻¹ ∘ fun t => Polynomial.X - Polynomial.C t) z := by
        funext z
        simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp
      rw [eulerFactorPolynomial, this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rw [e1, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ β.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    have : X ^ β.card = X ^ i * X ^ (β.card - i) := by rw [← pow_add]; congr 1; omega
    rw [this, inv_pow]
    field_simp

theorem sm {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖a j‖ ≤ C ^ j) {X : ℂ} (hX : ‖X‖ * C < 1) : Summable fun j => ‖a j * X ^ j‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
    rw [norm_mul, norm_pow, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (h j) (by positivity)) (summable_geometric_of_lt_one (by positivity) hX)

theorem one (β : Multiset ℂ) (X : ℂ) (hs' : Summable fun j => ‖hs (fun i => β.esymm i) β.card j * X ^ j‖) :
    (∑' j, hs (fun i => β.esymm i) β.card j * X ^ j) * eulerFactorPolynomial β X = 1 := by
  have hz : ∀ i ∉ Finset.range (β.card + 1), ((-1) ^ i * β.esymm i) * X ^ i = 0 := fun i hi => by
    rw [esymm_eq_zero_of_card_lt₆ β (by simpa using hi)]; simp
  have hg : Summable fun i => ‖((-1) ^ i * β.esymm i) * X ^ i‖ :=
    summable_of_ne_finset_zero (s := Finset.range (β.card + 1)) fun i hi => by rw [hz i hi, norm_zero]
  have ht : ∑' i, ((-1) ^ i * β.esymm i) * X ^ i = ∑ i ∈ Finset.range (β.card + 1), ((-1) ^ i * β.esymm i) * X ^ i := tsum_eq_sum hz
  rw [eul_sum, ← ht, mul_comm, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg hs', tsum_eq_single 0]
  · simp [esymm_zero_eq_one₅, hs]
  · intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have := rec0 β j
    calc _ = ∑ i ∈ Finset.range (j + 1 + 1), (((-1) ^ i * β.esymm i) * hs (fun i => β.esymm i) β.card (j + 1 - i)) * X ^ (j + 1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have : X ^ (j + 1) = X ^ i * X ^ (j + 1 - i) := by
            rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
          rw [this]; ring
      _ = 0 := by rw [← Finset.sum_mul, this, zero_mul]

def C1 (β : Multiset ℂ) : ℝ := 1 + ∑ i ∈ Finset.range β.card, ‖β.esymm (i + 1)‖

theorem C1_one (β : Multiset ℂ) : 1 ≤ C1 β := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem hs_bd (β : Multiset ℂ) (j : ℕ) : ‖hs (fun i => β.esymm i) β.card j‖ ≤ C1 β ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [hs]
    | succ j =>
      have h1 := C1_one β
      rw [hrec]
      calc _ ≤ ∑ i ∈ Finset.range (j + 1), ‖β.esymm (i + 1)‖ * C1 β ^ j := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact mul_le_mul_of_nonneg_left ((ih _ (by omega)).trans (pow_le_pow_right₀ h1 (Nat.sub_le _ _))) (norm_nonneg _)
        _ = (∑ i ∈ Finset.range (j + 1), ‖β.esymm (i + 1)‖) * C1 β ^ j := by rw [Finset.sum_mul]
        _ ≤ C1 β * C1 β ^ j := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : ∑ i ∈ Finset.range (j + 1), ‖β.esymm (i + 1)‖ ≤ ∑ i ∈ Finset.range β.card, ‖β.esymm (i + 1)‖ := by
              rw [← Finset.sum_filter_of_ne (p := fun i => i < β.card) (fun i _ h => by
                by_contra hc; exact h (by rw [esymm_eq_zero_of_card_lt₆ β (by omega), norm_zero]))]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) fun _ _ _ => norm_nonneg _
            unfold C1; linarith
        _ = C1 β ^ (j + 1) := by ring

end GeneralLinearForms.Proofs₂.CompleteHomogeneousBounds
