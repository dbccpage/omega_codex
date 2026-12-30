import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.LambdaOperations.SingleElements

noncomputable section

namespace PadicSections
namespace G

open HR AdamsPowerSeriesNewton NewtonIdentitySingle

theorem groupRingLambdaCoeff_newton_identity (e : UnitsGroupRing₂) (k : ℕ) (hk : 1 ≤ k) :
    groupRingPowerMap k e = (-1) ^ (k + 1) * (((k : ℕ) : UnitsGroupRing₂) * groupRingLambdaCoeff k e -
      ∑ i ∈ Finset.range k, groupRingLambdaCoeff (i + 1) e * signedAdamsCoeff e (k - (i + 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h1, h2⟩ := satisfiesNewtonIdentity_all e
  have h := congrArg (PowerSeries.coeff (n + 1)) h1
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i
      (lambdaSeriesUnit e : PowerSeries UnitsGroupRing₂) * PowerSeries.coeff j (signedAdamsSeries e)),
    Finset.sum_range_succ'] at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
  simp only [signedAdamsSeries, PowerSeries.coeff_mk, h2, one_mul, Nat.sub_zero] at h
  have hg : signedAdamsCoeff e (n + 1) = (-1) ^ (n + 2) * groupRingPowerMap (n + 1) e := by
    simp [signedAdamsCoeff]
  rw [hg] at h
  have hsq : ((-1 : UnitsGroupRing₂) ^ (n + 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [Nat.add_sub_add_right] at h
  simp only [groupRingLambdaCoeff, lambdaSeries_eq_lambdaSeriesUnit, Nat.add_sub_add_right]
  push_cast
  linear_combination (-((-1 : UnitsGroupRing₂) ^ (n + 2))) * h + (-(groupRingPowerMap (n + 1) e)) * hsq

theorem lambdaClosedAdamsClosed_holds : LambdaClosedAdamsClosed := by
  intro X UU hcl
  have part1 : ∀ e ∈ UU, ∀ μ : ℕ, 1 ≤ μ → (fun x => groupRingPowerMap μ (e x)) ∈ UU := by
    intro e he
    have hsgn : ∀ j : ℕ, ((-1 : X → UnitsGroupRing₂) ^ (j + 1)) ∈ UU :=
      fun j => UU.pow_mem (UU.neg_mem UU.one_mem) _
    have hF : ∀ j, (fun x => signedAdamsCoeff (e x) j) ∈ UU := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp only [signedAdamsCoeff, if_true]; exact UU.zero_mem
        · have hps : (fun x => groupRingPowerMap j (e x)) = ((-1 : X → UnitsGroupRing₂) ^ (j + 1)) *
              ((j : ℕ) • (fun x => groupRingLambdaCoeff j (e x)) - ∑ i ∈ Finset.range j,
                (fun x => groupRingLambdaCoeff (i + 1) (e x)) * (fun x => signedAdamsCoeff (e x) (j - (i + 1)))) := by
            funext x
            rw [groupRingLambdaCoeff_newton_identity (e x) j hj]
            simp [Finset.sum_apply, nsmul_eq_mul]
          have hmem : (fun x => groupRingPowerMap j (e x)) ∈ UU := by
            rw [hps]
            refine UU.mul_mem (hsgn j) (UU.sub_mem (UU.nsmul_mem (hcl e he j) _)
              (UU.sum_mem fun i hi => UU.mul_mem (hcl e he (i + 1)) (ih _ ?_)))
            have := Finset.mem_range.1 hi; omega
          have heq : (fun x => signedAdamsCoeff (e x) j) = ((-1 : X → UnitsGroupRing₂) ^ (j + 1)) * (fun x => groupRingPowerMap j (e x)) := by
            funext x; simp [signedAdamsCoeff, hj.ne']
          rw [heq]; exact UU.mul_mem (hsgn j) hmem
    intro μ hμ
    have heq : (fun x => groupRingPowerMap μ (e x)) = ((-1 : X → UnitsGroupRing₂) ^ (μ + 1)) * (fun x => signedAdamsCoeff (e x) μ) := by
      funext x
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, signedAdamsCoeff,
        if_neg (show μ ≠ 0 by omega)]
      have hs : ((-1 : UnitsGroupRing₂) ^ (μ + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      linear_combination (-(groupRingPowerMap μ (e x))) * hs
    rw [heq]; exact UU.mul_mem (hsgn μ) (hF μ)
  refine ⟨part1, ?_⟩
  intro m al hit _ hm hal hf
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · have hm1 : m = 1 := by omega
    subst hm1
    have hal1 : ∀ x, al x = 1 := fun x => by simpa using hal x
    have heq : (fun x => if hit x then MonoidAlgebra.single (al x)⁻¹ (1 : ℤ) else 0) =
        (fun x => if hit x then MonoidAlgebra.single (al x) (1 : ℤ) else 0) := by
      funext x; rw [hal1 x, inv_one]
    rw [heq]; exact hf
  · have hp := part1 _ hf (m - 1) (by omega)
    convert hp using 1
    funext x
    split_ifs with h
    · rw [psJ_single]
      have hx : al x ^ (m - 1) * al x = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hal]
      rw [eq_inv_of_mul_eq_one_left hx]
    · simp

end G
end PadicSections
