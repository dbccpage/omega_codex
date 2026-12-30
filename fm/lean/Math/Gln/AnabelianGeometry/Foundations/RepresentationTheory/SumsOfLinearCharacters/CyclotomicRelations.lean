import Mathlib

namespace PadicSections.G.FreeT1Rel

open Polynomial Finset

theorem coeff_geom_mul (N r : ℕ) (q : ℤ[X]) (hq : q.natDegree < N ∨ q = 0) (u v : ℕ)
    (hu : u < N) (hv : v < r) :
    ((∑ i ∈ range r, (X ^ N) ^ i) * q).coeff (u + N * v) = q.coeff u := by
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single v]
  · rw [← pow_mul, coeff_X_pow_mul']
    rw [if_pos (by nlinarith)]
    congr 1; omega
  · intro b _ hb
    rw [← pow_mul, coeff_X_pow_mul']
    split_ifs with h
    · rcases lt_or_gt_of_ne hb with h1 | h1
      · have h2 : N * (b + 1) ≤ N * v := Nat.mul_le_mul_left _ h1
        have h3 : N + N * b ≤ u + N * v := by rw [mul_add, mul_one] at h2; omega
        have : N ≤ u + N * v - N * b := Nat.le_sub_of_add_le h3
        rcases hq with hq | hq
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · simp [hq]
      · exfalso
        have h2 : N * (v + 1) ≤ N * b := Nat.mul_le_mul_left _ h1
        rw [mul_add, mul_one] at h2; omega
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hv) h

end PadicSections.G.FreeT1Rel

namespace PadicSections.G.FreeT1Rel

open Polynomial Finset

theorem lt_of_lt_lt {N r u v : ℕ} (hu : u < N) (hv : v < r) : u + N * v < N * r := by
  have : N * (v + 1) ≤ N * r := Nat.mul_le_mul_left _ hv
  rw [mul_add, mul_one] at this; omega

theorem rel_zero {r k : ℕ} (hr : r.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω (r ^ (k + 1)))
    (c : ℕ → ℤ) (hsum : ∑ j ∈ range (r ^ (k + 1)), (c j : ℂ) * ω ^ j = 0)
    (hmass : ∑ j ∈ range (r ^ (k + 1)), |c j| < r) : ∀ j < r ^ (k + 1), c j = 0 := by
  set m := r ^ (k + 1) with hm
  set N := r ^ k with hN
  have hmN : m = N * r := by rw [hm, hN, pow_succ]
  have hmpos : 0 < m := pow_pos hr.pos _
  set p : ℤ[X] := ∑ j ∈ range m, C (c j) * X ^ j with hp
  have hcoeff : ∀ j, p.coeff j = if j < m then c j else 0 := by
    intro j
    rw [hp, Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h'; exact absurd (Finset.mem_range.2 h) h'
    · apply Finset.sum_eq_zero
      intro b hb; rw [Finset.mem_range] at hb
      have : j ≠ b := by omega
      simp [this]
  have hev : aeval ω p = 0 := by
    rw [hp, map_sum]; simpa using hsum
  have hdvd : minpoly ℤ ω ∣ p := minpoly.isIntegrallyClosed_dvd (hω.isIntegral hmpos) hev
  rw [← cyclotomic_eq_minpoly hω hmpos, hm, cyclotomic_prime_pow_eq_geom_sum hr] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hPhi0 : (∑ i ∈ range r, (X ^ N : ℤ[X]) ^ i) ≠ 0 := by
    have := cyclotomic_ne_zero (r ^ (k + 1)) ℤ
    rwa [cyclotomic_prime_pow_eq_geom_sum hr] at this
  have hdegPhi : (∑ i ∈ range r, (X ^ N : ℤ[X]) ^ i).natDegree = N * (r - 1) := by
    have := natDegree_cyclotomic (r ^ (k + 1)) ℤ
    rw [cyclotomic_prime_pow_eq_geom_sum hr, Nat.totient_prime_pow_succ hr] at this
    exact this
  have hqdeg : q.natDegree < N ∨ q = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hlead : p.coeff (N * (r - 1) + q.natDegree) ≠ 0 := by
      rw [hq, ← hdegPhi, coeff_mul_degree_add_degree]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hPhi0) (leadingCoeff_ne_zero.2 h2)
    have h3 : N * (r - 1) + N = m := by
      rw [hmN]; have := hr.one_lt
      calc N * (r - 1) + N = N * (r - 1 + 1) := by ring
        _ = N * r := by congr 1; omega
    rw [hcoeff, if_neg (by omega)] at hlead
    exact hlead rfl
  have hPc : ∀ u v, u < N → v < r → c (u + N * v) = q.coeff u := by
    intro u v hu hv
    have h1 := hcoeff (u + N * v)
    rw [if_pos (by rw [hmN]; exact lt_of_lt_lt hu hv), hq, coeff_geom_mul N r q hqdeg u v hu hv] at h1
    exact h1.symm
  have hq0 : q = 0 := by
    ext u
    rw [coeff_zero]
    by_cases hu : u < N
    · by_contra hne
      have hsub : ∑ v ∈ range r, |c (u + N * v)| ≤ ∑ j ∈ range m, |c j| := by
        have hinj : Set.InjOn (fun v => u + N * v) (range r) := by
          intro a _ b _ hab
          have hNpos : 0 < N := pow_pos hr.pos _
          have : N * a = N * b := by simp only at hab; omega
          exact Nat.eq_of_mul_eq_mul_left hNpos this
        rw [← Finset.sum_image (f := fun j => |c j|) hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [Finset.mem_image] at hj
          obtain ⟨v, hv, rfl⟩ := hj
          rw [Finset.mem_range] at hv ⊢
          rw [hmN]; exact lt_of_lt_lt hu hv
        · intro _ _ _; exact abs_nonneg _
      have heq : ∑ v ∈ range r, |c (u + N * v)| = r * |q.coeff u| := by
        rw [Finset.sum_congr rfl (fun v hv => by rw [hPc u v hu (Finset.mem_range.1 hv)])]
        simp
      have : (1 : ℤ) ≤ |q.coeff u| := Int.one_le_abs hne
      have : (r : ℤ) ≤ r * |q.coeff u| := by nlinarith
      omega
    · rcases hqdeg with h | h
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · simp [h]
  intro j hj
  have := hcoeff j
  rw [if_pos hj, hq, hq0, mul_zero, coeff_zero] at this
  exact this.symm

end PadicSections.G.FreeT1Rel
