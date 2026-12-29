import WitnessedDifference.DyadicThreadTopologyPrices

/-! OWE-47, route (b). Convergence on the dyadic generators forces a single integer
exponent, and the generators separate every nonidentity character by a half turn. -/
namespace WitnessedDifference.DyadicCircleCharacters

open FiniteToContinuum.DyadicDualThreads
open WitnessedDifference.DyadicThreadTopologyPrices

def InArc (T : Thread) (n : Nat) (a : Int) : Prop :=
  (intThread a).t n = T.t n ∧ -((2 : Int)^n) < 4*a ∧ 4*a < (2 : Int)^n

/-- Eventually every generator value has a lift in the open quarter-turn arc. -/
def EventuallyInArc (T : Thread) := ∃ N, ∀ n, N ≤ n → ∃ a, InArc T n a

theorem restrict_eq {S T : Thread} {j n : Nat} (hj : j ≤ n) (e : S.t n = T.t n) :
    S.t j = T.t j := by
  rw [← prefix_agrees_with_natural S n j hj, ← prefix_agrees_with_natural T n j hj, e]

theorem arc_lifts_agree {T : Thread} {n : Nat} {a b : Int}
    (ha : InArc T n a) (hb : InArc T (n+1) b) : a = b := by
  obtain ⟨ea, la, ua⟩ := ha
  obtain ⟨eb, lb, ub⟩ := hb
  have ee := ea.trans (restrict_eq (Nat.le_succ n) eb).symm
  have cast (x : Int) : (((intThread x).t n : Nat) : Int) = x % ((2:Int)^n) :=
    Int.toNat_of_nonneg (integer_thread_bounds x n).1
  have em : a % ((2:Int)^n) = b % ((2:Int)^n) := by
    rw [← cast a, ← cast b, ee]
  have hd : ((2:Int)^n) ∣ a-b := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, em, Int.sub_self, Int.zero_emod]
  rw [Int.pow_succ] at lb ub
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    have pos : (0:Int) < (2:Int)^n := Int.pow_pos (by decide)
    omega)
  omega

theorem eventuallyInArc_iff_integer (T : Thread) : EventuallyInArc T ↔ IsIntegerThread T := by
  constructor
  · rintro ⟨N, hall⟩
    obtain ⟨a, ha⟩ := hall N (Nat.le_refl N)
    have tail : ∀ d, InArc T (N+d) a := by
      intro d
      induction d with
      | zero => exact ha
      | succ d ih =>
        obtain ⟨b, hb⟩ := hall (N+d+1) (by omega)
        exact (arc_lifts_agree ih hb).symm ▸ hb
    refine ⟨a, Thread.ext fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact (restrict_eq hn ha.1).symm
    · have e : N+(n-N) = n := by omega
      exact e ▸ (tail (n-N)).1.symm
  · rintro ⟨a, rfl⟩
    refine ⟨(4*a).natAbs, fun n hn => ⟨a, rfl, ?_⟩⟩
    have hn' := Nat.lt_two_pow_self (n := n)
    have cp : ((2^n : Nat) : Int) = (2:Int)^n := by simp
    constructor <;> omega

/-- Only the trivial thread avoids a half turn at every dyadic generator. -/
theorem no_half_turn_iff_zero (T : Thread) : (∀ n, T.t (n+1) ≠ 2^n) ↔ T = zeroThread := by
  constructor
  · intro h
    apply Thread.ext
    intro n
    change T.t n = 0
    induction n with
    | zero => have ht := T.lt 0; omega
    | succ n ih =>
      have hlt := T.lt (n+1)
      rw [two_pow_succ] at hlt
      rcases fiber (2^n) (T.t (n+1)) hlt with e | e
      · rwa [T.compat n, ih] at e
      · rw [T.compat n, ih, Nat.zero_add] at e
        exact False.elim (h n e)
  · rintro rfl n
    exact Nat.ne_of_lt (Nat.two_pow_pos n)

end WitnessedDifference.DyadicCircleCharacters
