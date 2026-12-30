import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Finset
variable {A : Type} [CommRing A] (D : Derivation ℤ A A) (h : A)
def twistedDerivation : A → A := fun b => D b + h * b
def twistedPowerPart : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => D (twistedPowerPart n 0)
  | n + 1, j + 1 => D (twistedPowerPart n (j + 1)) + h * twistedPowerPart n j
theorem twistedPowerPart_succ_succ (n j : ℕ) : twistedPowerPart D h (n + 1) (j + 1) = D (twistedPowerPart D h n (j + 1)) + h * twistedPowerPart D h n j := rfl
theorem twistedPowerPart_succ_one (n : ℕ) : twistedPowerPart D h (n + 1) 1 = D (twistedPowerPart D h n 1) + h * twistedPowerPart D h n 0 := rfl
theorem twistedPowerPart_zero_right : ∀ n, twistedPowerPart D h (n + 1) 0 = 0
  | 0 => D.map_one_eq_zero
  | n + 1 => (congrArg D (twistedPowerPart_zero_right n)).trans (map_zero D)
theorem twistedPowerPart_of_lt : ∀ n j, n < j → twistedPowerPart D h n j = 0
  | 0, 0, l => absurd l (lt_irrefl _)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, l => absurd l (Nat.not_lt_zero _)
  | n + 1, j + 1, l => by rw [twistedPowerPart_succ_succ, twistedPowerPart_of_lt n (j + 1) (by omega), twistedPowerPart_of_lt n j (by omega), map_zero, mul_zero, add_zero]
theorem twistedPowerPart_self : ∀ n, twistedPowerPart D h n n = h ^ n
  | 0 => (pow_zero h).symm
  | n + 1 => by rw [twistedPowerPart_succ_succ, twistedPowerPart_of_lt D h n (n + 1) (Nat.lt_succ_self n), map_zero, zero_add, twistedPowerPart_self n, pow_succ']
theorem twistedPowerPart_succ_one_eq_iterate : ∀ n, twistedPowerPart D h (n + 1) 1 = D^[n] h
  | 0 => by rw [twistedPowerPart_succ_one]; exact (congrArg (· + h * 1) (map_zero D)).trans (by simp)
  | n + 1 => by rw [twistedPowerPart_succ_one, twistedPowerPart_succ_one_eq_iterate n, twistedPowerPart_zero_right, mul_zero, add_zero, Function.iterate_succ_apply']
theorem twistedPowerPart_sum : ∀ n m, n < m → (twistedDerivation D h)^[n] 1 = ∑ j ∈ range m, twistedPowerPart D h n j
  | _, 0, l => absurd l (Nat.not_lt_zero _)
  | 0, m + 1, _ => by rw [sum_range_succ']; exact (add_eq_right.2 (sum_eq_zero fun _ _ => rfl)).symm
  | n + 1, m + 1, l => by
    rw [Function.iterate_succ_apply']
    refine (congrArg₂ (fun x y => D x + h * y) (twistedPowerPart_sum n (m + 1) (by omega)) (twistedPowerPart_sum n m (by omega))).trans ?_
    rw [sum_range_succ' _ m, sum_range_succ' _ m, map_add, map_sum, mul_sum]
    simp only [twistedPowerPart_succ_succ, sum_add_distrib]
    exact (add_right_comm _ _ _).trans rfl
theorem sum_antidiagonal_choose_pascal (u v : ℕ → A) (n : ℕ) : ∑ x ∈ antidiagonal (n + 1), ((n + 1).choose x.1 : A) * (u x.1 * v x.2) = ∑ x ∈ antidiagonal n, (n.choose x.1 : A) * (u (x.1 + 1) * v x.2 + u x.1 * v (x.2 + 1)) := by
  refine (sum_antidiagonal_choose_succ_mul (fun i k => u i * v k) n).trans ?_
  simp only [mul_add, sum_add_distrib]
  rw [add_comm]
  exact congrArg (· + _) (sum_congr rfl fun x m => by rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 m).symm])
theorem derivation_sum_antidiagonal_choose_mul (u v : ℕ → A) (n : ℕ) : D (∑ x ∈ antidiagonal n, (n.choose x.1 : A) * (u x.1 * v x.2)) = ∑ x ∈ antidiagonal n, (n.choose x.1 : A) * (D (u x.1) * v x.2 + u x.1 * D (v x.2)) := by
  rw [map_sum]
  exact sum_congr rfl fun x _ => by simp only [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul, mul_zero, add_zero]; ring
theorem sum_antidiagonal_choose_prime {p : ℕ} (hp : p.Prime) (p0 : (p : A) = 0) (f : ℕ → ℕ → A) : ∑ x ∈ antidiagonal p, (p.choose x.1 : A) * f x.1 x.2 = f 0 p + f p 0 := by
  rw [sum_eq_add (0, p) (p, 0) (fun e => hp.ne_zero (congrArg Prod.fst e).symm) (fun x m n => ?_) (fun m => absurd (mem_antidiagonal.2 (zero_add p)) m) fun m => absurd (mem_antidiagonal.2 (add_zero p)) m]
  · simp
  have e := mem_antidiagonal.1 m
  obtain ⟨d, o⟩ := hp.dvd_choose_self (k := x.1) (fun z => n.1 (Prod.ext z (by simp only; omega))) (lt_of_le_of_ne (by omega) fun z => n.2 (Prod.ext z (by simp only; omega)))
  rw [o, Nat.cast_mul, p0, zero_mul, zero_mul]
theorem scaledDerivative_lin (x : A) : ∀ n, (twistedDerivation D h)^[n] x = ∑ y ∈ antidiagonal n, (n.choose y.1 : A) * ((twistedDerivation D h)^[y.1] 1 * D^[y.2] x)
  | 0 => by simp
  | n + 1 => by
    refine .trans ?_ (sum_antidiagonal_choose_pascal (fun i => (twistedDerivation D h)^[i] 1) (fun k => D^[k] x) n).symm
    rw [Function.iterate_succ_apply', scaledDerivative_lin x n]
    refine (congrArg (· + _) (derivation_sum_antidiagonal_choose_mul D (fun i => (twistedDerivation D h)^[i] 1) (fun k => D^[k] x) n)).trans ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by simp only [Function.iterate_succ_apply', twistedDerivation]; ring
theorem sum_choose_twistedPowerPart_zero_left (v : ℕ → A) (n : ℕ) : ∑ x ∈ antidiagonal n, (n.choose x.1 : A) * (twistedPowerPart D h x.1 0 * v x.2) = v n := by
  rw [sum_eq_single (0, n) (fun x m o => ?_) fun m => absurd (mem_antidiagonal.2 (zero_add n)) m]
  · simp [twistedPowerPart]
  obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero fun z : x.1 = 0 => o (Prod.ext z (by have := mem_antidiagonal.1 m; simp only; omega))
  rw [e, twistedPowerPart_zero_right, zero_mul, mul_zero]
theorem sum_choose_twistedPowerPart_zero_right (u : ℕ → A) (n : ℕ) : ∑ x ∈ antidiagonal n, (n.choose x.1 : A) * (u x.1 * twistedPowerPart D h x.2 0) = u n := by
  rw [sum_eq_single (n, 0) (fun x m o => ?_) fun m => absurd (mem_antidiagonal.2 (add_zero n)) m]
  · simp [twistedPowerPart]
  obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero fun z : x.2 = 0 => o (Prod.ext (by have := mem_antidiagonal.1 m; simp only; omega) z)
  rw [e, twistedPowerPart_zero_right, mul_zero, mul_zero]
theorem twistedPowerPart_euler_identity : ∀ n j, ((j + 1 : ℕ) : A) * twistedPowerPart D h n (j + 1) = ∑ x ∈ antidiagonal n, (n.choose x.1 : A) * (twistedPowerPart D h x.1 j * twistedPowerPart D h x.2 1)
  | n, 0 => by rw [sum_choose_twistedPowerPart_zero_left D h (fun k => twistedPowerPart D h k 1) n]; simp
  | 0, j + 1 => by simp [twistedPowerPart]
  | n + 1, j + 1 => by
    have a := twistedPowerPart_euler_identity n (j + 1)
    have e1 : ((j + 1 + 1 : ℕ) : A) * D (twistedPowerPart D h n (j + 1 + 1)) = _ := .trans (by simp only [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul, mul_zero, add_zero]) ((congrArg D a).trans (derivation_sum_antidiagonal_choose_mul D (fun i => twistedPowerPart D h i (j + 1)) (fun k => twistedPowerPart D h k 1) n))
    refine .trans ?_ (sum_antidiagonal_choose_pascal (fun i => twistedPowerPart D h i (j + 1)) (fun k => twistedPowerPart D h k 1) n).symm
    calc _ = ((j + 1 + 1 : ℕ) : A) * D (twistedPowerPart D h n (j + 1 + 1)) + h * (((j + 1 : ℕ) : A) * twistedPowerPart D h n (j + 1)) + h * twistedPowerPart D h n (j + 1) := by rw [twistedPowerPart_succ_succ]; push_cast; ring
      _ = _ := by
        rw [e1, twistedPowerPart_euler_identity n j, ← sum_choose_twistedPowerPart_zero_right D h (fun i => twistedPowerPart D h i (j + 1)) n, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by simp only [twistedPowerPart_succ_succ]; ring
theorem eq_zero_of_natCast_mul_eq_zero_of_lt_prime {p j : ℕ} (hp : p.Prime) (p0 : (p : A) = 0) (j0 : 0 < j) (l : j < p) {x : A} (e : (j : A) * x = 0) : x = 0 := by
  obtain ⟨m, -, o⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt j0 l)).symm) hp.one_lt
  have w : (j : A) * m = 1 := by rw [← Nat.cast_mul, ← Nat.div_add_mod (j * m) p, o]; simp [p0]
  rw [← one_mul x, ← w, mul_right_comm, e, zero_mul]
theorem scaledDerivative_holds : ConnectionPthPower := by
  intro p A _ D hp p0 Dp h a
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  refine (scaledDerivative_lin D h a _).trans ((sum_antidiagonal_choose_prime hp p0 fun i k => (twistedDerivation D h)^[i] 1 * D^[k] a).trans ?_)
  rw [Dp, mul_zero, zero_add, twistedPowerPart_sum D h _ _ (Nat.lt_succ_self _), sum_eq_add 1 (q + 1) hp.one_lt.ne (fun j m n => ?_) (fun m => absurd (mem_range.2 (by omega)) m) fun m => absurd (mem_range.2 (by omega)) m]
  · rw [twistedPowerPart_succ_one_eq_iterate, twistedPowerPart_self, add_comm]; rfl
  have l := mem_range.1 m
  match j, n, l with
  | 0, _, _ => exact twistedPowerPart_zero_right D h q
  | 1, n, _ => exact absurd rfl n.1
  | j + 2, n, l =>
    refine eq_zero_of_natCast_mul_eq_zero_of_lt_prime hp p0 (Nat.succ_pos (j + 1)) (lt_of_le_of_ne (by omega) n.2) ((twistedPowerPart_euler_identity D h _ (j + 1)).trans ((sum_antidiagonal_choose_prime hp p0 fun i k => twistedPowerPart D h i (j + 1) * twistedPowerPart D h k 1).trans ?_))
    simp [twistedPowerPart]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
