import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.RootsOfUnitySums

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open Polynomial

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime]

theorem isPrimitiveRoot_prime_pow_iff {n : ℕ} (hn : 0 < n) {ζ : K} (h : ζ ^ p ^ n = 1) :
    IsPrimitiveRoot ζ (p ^ n) ↔ ζ ^ p ^ (n - 1) ≠ 1 := by
  constructor
  · intro hζ
    exact hζ.pow_ne_one_of_pos_of_lt (pow_pos hp.out.pos _).ne'
      (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
  · intro hne
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ho := orderOf_eq_prime_pow (p := p) (n := m) (by simpa using hne) h
    rw [← ho]
    exact IsPrimitiveRoot.orderOf ζ

theorem sum_prim {n : ℕ} (hn : 0 < n) (f : K → K) :
    ∑ ζ ∈ primitiveRoots (p ^ n) K, f ζ =
      ∑ ζ ∈ nthRootsFinset (p ^ n) (1 : K), f ζ - ∑ ζ ∈ nthRootsFinset (p ^ (n - 1)) (1 : K), f ζ := by
  classical
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  have hpos' : 0 < p ^ (n - 1) := pow_pos hp.out.pos (n - 1)
  have e1 : primitiveRoots (p ^ n) K =
      (nthRootsFinset (p ^ n) (1 : K)).filter (fun ζ => ¬ ζ ^ p ^ (n - 1) = 1) := by
    ext ζ
    rw [mem_primitiveRoots hpos, Finset.mem_filter, Polynomial.mem_nthRootsFinset hpos]
    constructor
    · intro h
      exact ⟨h.pow_eq_one, (isPrimitiveRoot_prime_pow_iff hn h.pow_eq_one).1 h⟩
    · rintro ⟨h1, h2⟩
      exact (isPrimitiveRoot_prime_pow_iff hn h1).2 h2
  have e2 : nthRootsFinset (p ^ (n - 1)) (1 : K) =
      (nthRootsFinset (p ^ n) (1 : K)).filter (fun ζ => ζ ^ p ^ (n - 1) = 1) := by
    ext ζ
    rw [Finset.mem_filter, Polynomial.mem_nthRootsFinset hpos, Polynomial.mem_nthRootsFinset hpos']
    constructor
    · intro h
      refine ⟨?_, h⟩
      have e : p ^ n = p ^ (n - 1) * p := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e, pow_mul, h, one_pow]
    · exact fun h => h.2
  rw [e1, e2, eq_sub_iff_add_eq, add_comm]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem ramanujan_sum_prime_pow {n : ℕ} (hn : 0 < n) {ζ0 : K} (hζ0 : IsPrimitiveRoot ζ0 (p ^ n)) (j : ℕ) :
    ∑ ζ ∈ primitiveRoots (p ^ n) K, ζ ^ j =
      (if p ^ n ∣ j then ((p ^ n : ℕ) : K) else 0) -
        (if p ^ (n - 1) ∣ j then ((p ^ (n - 1) : ℕ) : K) else 0) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  have hpos' : 0 < p ^ (n - 1) := pow_pos hp.out.pos (n - 1)
  have h1 : IsPrimitiveRoot (ζ0 ^ p) (p ^ (n - 1)) := hζ0.pow hpos (by
    rw [← pow_succ']
    congr 1
    omega)
  rw [sum_prim hn, sum_nthRootsFinset_pow hpos hζ0, sum_nthRootsFinset_pow hpos' h1]

theorem sum_ite_dvd_succ_eq_div (N A : ℕ) : ∑ j ∈ Finset.range A, (if N ∣ j + 1 then 1 else 0 : ℕ) = A / N := by
  induction A with
  | zero => simp
  | succ A ih => rw [Finset.sum_range_succ, ih, Nat.succ_div]

theorem count_K (N A : ℕ) (c : K) :
    ∑ j ∈ Finset.range A, (if N ∣ j + 1 then c else 0) = c * ((A / N : ℕ) : K) := by
  rw [← sum_ite_dvd_succ_eq_div N A, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem mul_inv_sub_one_mul_pow_sub_one {ζ : K} (h : ζ ≠ 1) (A : ℕ) :
    ζ * (ζ - 1)⁻¹ * (ζ ^ A - 1) = ∑ j ∈ Finset.range A, ζ ^ (j + 1) := by
  have hs : ζ - 1 ≠ 0 := sub_ne_zero.2 h
  have e : ∑ j ∈ Finset.range A, ζ ^ (j + 1) = ζ * ∑ j ∈ Finset.range A, ζ ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, geom_sum_eq h]
  field_simp

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
