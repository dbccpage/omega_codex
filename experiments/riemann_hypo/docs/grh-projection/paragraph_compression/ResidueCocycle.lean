import Init

set_option autoImplicit false

/-!
# Closed residue reports, and the linear report they also admit

`d1 F(m,n) = F(n) - F(m)` and `d2 A(ℓ,m,n) = A(m,n) - A(ℓ,n) + A(ℓ,m)`.
Every difference `A = d1 E` is closed. Among primitives of that report, the
normalization `F(1) = 0` selects `E` once `E(1) = 0`.

At modulus `1` there is one residue, so a change of basis does not change
the demand. The closed report `A(m,n) = n - m` has primitive `F(n) = n - 1`.
That primitive grows linearly, so closure alone is not a square-root budget.

The excluded property is prime-power support. `F(n+1) - F(n)` for the linear
primitive is `1` at every `n`, including the step into `6`, and `6` is not a
prime power. A von Mangoldt increment is zero off prime powers.
-/

namespace GRH.ResidueCocycle

def d1 (F : Nat → Rat) (m n : Nat) : Rat := F n - F m

def d2 (A : Nat → Nat → Rat) (ℓ m n : Nat) : Rat := A m n - A ℓ n + A ℓ m

theorem d2_d1_zero (F : Nat → Rat) (ℓ m n : Nat) : d2 (d1 F) ℓ m n = 0 := by
  simp [d1, d2]
  grind

theorem difference_closed (E : Nat → Rat) (ℓ m n : Nat) :
    d2 (fun m n => E n - E m) ℓ m n = 0 :=
  d2_d1_zero E ℓ m n

theorem unique_normalized_primitive (F G : Nat → Rat) (hF : F 1 = 0) (hG : G 1 = 0)
    (h : ∀ m n, d1 F m n = d1 G m n) (n : Nat) : F n = G n := by
  have h1 := h 1 n
  simp only [d1, hF, hG] at h1
  grind

/-- At `q = 1` the unit group has one point. Reindexing it leaves the demand. -/
theorem q1_basis_does_not_change_demand (E : Unit → Nat → Rat) (σ : Unit → Unit) (x : Nat) :
    E (σ ()) x = E () x := by
  cases hσ : σ ()
  rfl

def linearA (m n : Nat) : Rat := (n : Rat) - (m : Rat)

def linearF (n : Nat) : Rat := (n : Rat) - 1

theorem linear_closed (ℓ m n : Nat) : d2 linearA ℓ m n = 0 := by
  simp [d2, linearA]
  grind

theorem linear_normalized : linearF 1 = 0 := by
  simp [linearF]
  grind

theorem linear_is_primitive (m n : Nat) : d1 linearF m n = linearA m n := by
  simp [d1, linearF, linearA]
  grind

/-- `(n - 1)^2 > C^2 n` at `n = C^2 + 2`, so no linear primitive obeys a square-root bound. -/
theorem linear_exceeds_square_root (C : Nat) :
    C * C * (C * C + 2) < (C * C + 1) * (C * C + 1) := by
  let a := C * C
  have hmul : (a + 1) * (a + 1) = a * (a + 2) + 1 := by
    calc
      (a + 1) * (a + 1) = (a + 1) * a + (a + 1) * 1 := by rw [Nat.mul_add]
      _ = (a + 1) * a + (a + 1) := by rw [Nat.mul_one]
      _ = a * a + 1 * a + (a + 1) := by rw [Nat.add_mul]
      _ = a * a + a + (a + 1) := by rw [Nat.one_mul]
      _ = a * a + (a + a) + 1 := by simp [Nat.add_assoc]
      _ = a * a + a * 2 + 1 := by rw [Nat.mul_two]
      _ = a * (a + 2) + 1 := by rw [← Nat.mul_add]
  have hlt : a * (a + 2) < a * (a + 2) + 1 := Nat.lt_succ_self _
  have hgoal : a * (a + 2) < (a + 1) * (a + 1) := by
    rw [hmul]
    exact hlt
  change a * (a + 2) < (a + 1) * (a + 1)
  exact hgoal

def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

def IsPrimePower (n : Nat) : Prop := ∃ p k, IsPrime p ∧ 1 ≤ k ∧ p ^ k = n

theorem two_dvd_six : 2 ∣ 6 := ⟨3, rfl⟩

theorem three_dvd_six : 3 ∣ 6 := ⟨2, rfl⟩

theorem six_not_prime : ¬ IsPrime 6 := by
  intro h
  have h2 := h.2 2 two_dvd_six
  omega

theorem pow_ge_self (p k : Nat) (hp : 0 < p) (hk : 1 ≤ k) : p ≤ p ^ k := by
  have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp hk
  rwa [Nat.pow_one] at h1

theorem six_not_prime_power : ¬ IsPrimePower 6 := by
  intro h
  rcases h with ⟨p, k, hp, hk, hpow⟩
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  cases k with
  | zero =>
    have hk0 : (1 : Nat) ≤ 0 := hk
    omega
  | succ k =>
    cases k with
    | zero =>
      have hp6 : p = 6 := by
        rw [Nat.pow_one] at hpow
        exact hpow
      subst hp6
      have hdiv := hp.2 2 two_dvd_six
      cases hdiv with
      | inl h1 => omega
      | inr h6 => omega
    | succ k =>
      cases k with
      | zero =>
        have hsq : p * p = 6 := by
          rw [Nat.pow_succ, Nat.pow_one, Nat.mul_comm] at hpow
          exact hpow
        by_cases h2 : p = 2
        · subst h2
          have : (2 : Nat) * 2 = 6 := hsq
          omega
        · have h3 : 3 ≤ p := by omega
          have hleft : 3 * 3 ≤ p * 3 := Nat.mul_le_mul_right 3 h3
          have hright : p * 3 ≤ p * p := Nat.mul_le_mul_left p h3
          have h9 : 9 ≤ p * p := Nat.le_trans hleft hright
          have : 9 ≤ 6 := by
            rw [hsq] at h9
            exact h9
          omega
      | succ k =>
        have h3 : 3 ≤ k + 3 := by omega
        have h8 : 2 ^ 3 ≤ p ^ (k + 3) := by
          have hbase : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
          have htail : p ^ 3 ≤ p ^ (k + 3) := Nat.pow_le_pow_right hp0 h3
          exact Nat.le_trans hbase htail
        have : 8 ≤ 6 := by
          rw [hpow] at h8
          exact h8
        omega

def step (F : Nat → Rat) (n : Nat) : Rat := F (n + 1) - F n

theorem linear_step_one (n : Nat) : step linearF n = 1 := by
  simp [step, linearF]
  grind

/-- Equal closure reports, incompatible outputs.
`linearA` is closed and its normalized primitive steps by `1` at `6`.
A prime-power-supported increment cannot take that step. -/
theorem linear_pair_against_prime_support :
    d2 linearA 0 5 6 = 0 ∧ step linearF 5 = 1 ∧ ¬ IsPrimePower (5 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact linear_closed 0 5 6
  · exact linear_step_one 5
  · exact six_not_prime_power

/-- Two classes, as at modulus `4`. The square splits into the trivial character
and the non-principal character. This identity does not bound either square. -/
theorem two_class_square (f1 f3 : Rat) :
    ((f1 + f3) ^ 2 + (f1 - f3) ^ 2) = 2 * (f1 ^ 2 + f3 ^ 2) := by
  grind

end GRH.ResidueCocycle

#print axioms GRH.ResidueCocycle.d2_d1_zero
#print axioms GRH.ResidueCocycle.unique_normalized_primitive
#print axioms GRH.ResidueCocycle.q1_basis_does_not_change_demand
#print axioms GRH.ResidueCocycle.linear_is_primitive
#print axioms GRH.ResidueCocycle.linear_exceeds_square_root
#print axioms GRH.ResidueCocycle.six_not_prime_power
#print axioms GRH.ResidueCocycle.linear_pair_against_prime_support
#print axioms GRH.ResidueCocycle.two_class_square
