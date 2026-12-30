import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

private theorem sq_le_two_pow (t : ℕ) (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

theorem chebotarev_asymptotics_holds : ExpDominatesLinearMulSqrt := by
  intro q C hq
  refine ⟨2 * (8 * C + 5), fun n hn => ?_⟩
  set t := n - n / 2 with ht_def
  have hk : 8 * C + 5 ≤ n / 2 := by omega
  have htk : n / 2 ≤ t := by omega
  have hnt : n ≤ 2 * t := by omega
  have hnsum : n = n / 2 + t := by omega
  have ht4 : 4 ≤ t := by omega
  have h8 : 8 * C * t < 2 ^ t := by
    have := sq_le_two_pow t ht4
    have : 8 * C * t < t * t := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      omega
    nlinarith
  have hqpos : 0 < q ^ (n / 2) := pow_pos (by omega) _
  have h1 : 1 ≤ q ^ (n / 2) := hqpos
  have h2t : 2 ^ t ≤ q ^ t := Nat.pow_le_pow_left hq t
  calc 2 * C * n * (q ^ (n / 2) + 1) ≤ 2 * C * n * (2 * q ^ (n / 2)) := by
        apply Nat.mul_le_mul_left; omega
    _ ≤ 8 * C * t * q ^ (n / 2) := by
        have : 2 * C * n * 2 ≤ 8 * C * t := by nlinarith
        calc 2 * C * n * (2 * q ^ (n / 2)) = (2 * C * n * 2) * q ^ (n / 2) := by ring
          _ ≤ 8 * C * t * q ^ (n / 2) := Nat.mul_le_mul_right _ this
    _ < 2 ^ t * q ^ (n / 2) := Nat.mul_lt_mul_of_pos_right h8 hqpos
    _ ≤ q ^ t * q ^ (n / 2) := Nat.mul_le_mul_right _ h2t
    _ = q ^ n := by rw [← pow_add, add_comm, ← hnsum]

end FunctionFieldChebotarev
end G
end PadicSections
