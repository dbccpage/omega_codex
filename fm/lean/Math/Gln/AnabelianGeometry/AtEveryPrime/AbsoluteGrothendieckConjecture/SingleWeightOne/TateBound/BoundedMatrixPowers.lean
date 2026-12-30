import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.BoundedMatrixPowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CyclotomicTowerEstimates.LiftingTheExponent

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_add_one_pow_sub_one_eq_mul_one_add_atEveryPrime (hp3 : 2 ≤ p) {J : Type} [Nonempty J] (Z : nullColMatrix ℂ_[p] J)
    (hZ2 : ‖Z‖ ≤ ((p : ℝ) ^ 2)⁻¹) :
    ∃ e : nullColMatrix ℂ_[p] J, ‖e‖ ≤ (p : ℝ)⁻¹ ∧
      (Z + 1) ^ p - 1 = (p : nullColMatrix ℂ_[p] J) * Z * (1 + e) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hZ := hZ2.trans AbsoluteGrothendieck.Q2.inv_prime_sq_le_inv_prime
  have hZ1 : ‖Z‖ ≤ 1 := hZ.trans (inv_le_one_of_one_le₀ hp1.le)
  set S : nullColMatrix ℂ_[p] J := ∑ m ∈ Finset.range (p - 1),
    Z ^ (m + 1) * ((p.choose (m + 2) : ℕ) : nullColMatrix ℂ_[p] J) with hS
  have hpp : ((p : ℝ)⁻¹) ^ 2 = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := sq _
  refine ⟨nullColScalarMatrix ((p : ℂ_[p])⁻¹) * S, ?_, ?_⟩
  · have hSn : ‖S‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      refine (norm_mul_le _ _).trans ?_
      have hpow : ‖Z ^ (m + 1)‖ ≤ ‖Z‖ ^ (m + 1) := norm_pow_le' Z (Nat.succ_pos m)
      rcases Nat.lt_or_ge (m + 2) p with hlt | hge
      · have hc := (norm_natCast_nullColMatrix_le (J := J) (p.choose (m + 2))).trans
          (norm_prime_choose_le_inv (m + 2) (by omega) hlt)
        have hZm : ‖Z ^ (m + 1)‖ ≤ (p : ℝ)⁻¹ := by
          refine hpow.trans ?_
          calc ‖Z‖ ^ (m + 1) ≤ ‖Z‖ ^ 1 :=
                pow_le_pow_of_le_one (norm_nonneg _) hZ1 (Nat.le_add_left 1 m)
            _ ≤ (p : ℝ)⁻¹ := by rw [pow_one]; exact hZ
        calc ‖Z ^ (m + 1)‖ * ‖((p.choose (m + 2) : ℕ) : nullColMatrix ℂ_[p] J)‖
            ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by gcongr
          _ = ((p : ℝ)⁻¹) ^ 2 := hpp.symm
      · have hm' : m + 2 = p := by omega
        rw [hm', Nat.choose_self, Nat.cast_one, norm_one, mul_one]
        calc ‖Z ^ (m + 1)‖ ≤ ‖Z‖ ^ (m + 1) := hpow
          _ ≤ ‖Z‖ := pow_le_of_le_one (norm_nonneg _) hZ1 m.succ_ne_zero
          _ ≤ ((p : ℝ)⁻¹) ^ 2 := by rwa [inv_pow]
    have hpn : ‖((p : ℂ_[p]))⁻¹‖ = p := by
      rw [norm_inv, padicComplex_norm_prime₄, inv_inv]
    calc ‖nullColScalarMatrix ((p : ℂ_[p])⁻¹) * S‖ ≤ ‖((p : ℂ_[p]))⁻¹‖ * ‖S‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_nullColScalarMatrix_le _) (norm_nonneg _))
      _ ≤ p * ((p : ℝ)⁻¹) ^ 2 := by rw [hpn]; gcongr
      _ = (p : ℝ)⁻¹ := by field_simp
  · have hexp : (Z + 1) ^ p - 1 = (p : nullColMatrix ℂ_[p] J) * Z + Z * S := by
      rw [(Commute.one_right Z).add_pow, Finset.sum_range_succ', pow_zero, one_pow, one_mul,
        Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
      have hsplit : ∑ m ∈ Finset.range p, Z ^ (m + 1) * 1 ^ (p - (m + 1)) *
          ((p.choose (m + 1) : ℕ) : nullColMatrix ℂ_[p] J) =
          ∑ m ∈ Finset.range (p - 1 + 1), Z ^ (m + 1) *
            ((p.choose (m + 1) : ℕ) : nullColMatrix ℂ_[p] J) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [one_pow, mul_one]
      rw [hsplit, Finset.sum_range_succ', zero_add, pow_one, Nat.choose_one_right, hS,
        Finset.mul_sum, add_comm]
      congr 1
      · exact (Nat.cast_commute p Z).symm.eq ▸ rfl
      · refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← mul_assoc, ← pow_succ']
    rw [hexp, mul_add, mul_one, ← mul_assoc]
    congr 1
    have hcomm : (p : nullColMatrix ℂ_[p] J) * Z = Z * (p : nullColMatrix ℂ_[p] J) := Nat.cast_commute p Z
    have hpne : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [hcomm, nullColMatrix_natCast_eq_scalarMatrix, mul_assoc Z, ← nullColScalarMatrix_mul, mul_inv_cancel₀ hpne,
      nullColScalarMatrix_one, mul_one]

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
