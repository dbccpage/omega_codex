import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped WithZero
noncomputable section
namespace ArtinGaloisProofs.ExtendedLevelNeat

section nrm
variable {L : Type} [Field L] (v : Valuation L ℤᵐ⁰) {ι : Type} [Fintype ι] [DecidableEq ι]

def nrm (X : Matrix ι ι L) : ℤᵐ⁰ := Finset.univ.sup fun ij : ι × ι => v (X ij.1 ij.2)

theorem le_nrm (X : Matrix ι ι L) (i j : ι) : v (X i j) ≤ nrm v X :=
  Finset.le_sup (f := fun ij : ι × ι => v (X ij.1 ij.2)) (Finset.mem_univ (i, j))

theorem nrm_le {X : Matrix ι ι L} {r : ℤᵐ⁰} (h : ∀ i j, v (X i j) ≤ r) : nrm v X ≤ r :=
  Finset.sup_le fun ij _ => h ij.1 ij.2

theorem nrm_lt {X : Matrix ι ι L} {r : ℤᵐ⁰} (h0 : 0 < r) (h : ∀ i j, v (X i j) < r) : nrm v X < r :=
  (Finset.sup_lt_iff (by simpa using h0)).2 fun ij _ => h ij.1 ij.2

theorem nrm_add (X Y : Matrix ι ι L) : nrm v (X + Y) ≤ max (nrm v X) (nrm v Y) :=
  nrm_le v fun i j => (v.map_add _ _).trans (max_le_max (le_nrm v X i j) (le_nrm v Y i j))

theorem nrm_neg (X : Matrix ι ι L) : nrm v (-X) = nrm v X := by
  unfold nrm; simp [Valuation.map_neg]

theorem nrm_zero : nrm v (0 : Matrix ι ι L) = 0 := by unfold nrm; simp

theorem nrm_mul (X Y : Matrix ι ι L) : nrm v (X * Y) ≤ nrm v X * nrm v Y := by
  refine nrm_le v fun i j => ?_
  rw [Matrix.mul_apply]
  refine v.map_sum_le fun k _ => ?_
  rw [v.map_mul]; exact mul_le_mul' (le_nrm v X i k) (le_nrm v Y k j)

theorem valuation_natCast_le_one₁₀ (n : ℕ) : v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_intCast_le_one₆ (n : ℤ) : v (n : L) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast]; exact valuation_natCast_le_one₁₀ v m
  · rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact valuation_natCast_le_one₁₀ v m

theorem nrm_nsmul (c : ℕ) (X : Matrix ι ι L) : nrm v (c • X) ≤ v (c : L) * nrm v X :=
  nrm_le v fun i j => by
    rw [Matrix.smul_apply, nsmul_eq_mul, v.map_mul]; exact mul_le_mul' le_rfl (le_nrm v X i j)

theorem nrm_pow_le (X : Matrix ι ι L) (m : ℕ) : nrm v (X ^ (m + 1)) ≤ nrm v X ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ _ (m + 1)]; exact (nrm_mul v _ _).trans (mul_le_mul' ih le_rfl)

theorem nrm_sum_lt (s : Finset ℕ) (f : ℕ → Matrix ι ι L) {b : ℤᵐ⁰} (hb : 0 < b)
    (h : ∀ m ∈ s, nrm v (f m) < b) : nrm v (∑ m ∈ s, f m) < b :=
  Finset.sum_induction f (fun M => nrm v M < b)
    (fun _ _ ha hb' => lt_of_le_of_lt (nrm_add v _ _) (max_lt ha hb')) (by rw [nrm_zero]; exact hb) h

theorem binom (X : Matrix ι ι L) (k : ℕ) :
    (1 + X) ^ (k + 1) = ∑ m ∈ Finset.range k, (k + 1).choose (m + 2) • X ^ (m + 2) + (k + 1) • X + 1 := by
  rw [add_comm (1 : Matrix ι ι L) X, (Commute.one_right X).add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one,
    Nat.choose_one_right, ← nsmul_eq_mul']

end nrm

section tors
variable {L : Type} [Field L] (v : Valuation L ℤᵐ⁰) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_max [Nonempty ι] (X : Matrix ι ι L) : ∃ i j, v (X i j) = nrm v X := by
  obtain ⟨ij, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (ι × ι)) Finset.univ_nonempty
    (fun ij : ι × ι => v (X ij.1 ij.2))
  exact ⟨ij.1, ij.2, h.symm⟩

theorem nrm_pos {X : Matrix ι ι L} (hX : X ≠ 0) : 0 < nrm v X := by
  obtain ⟨i, j, h⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra h; push Not at h; exact hX (Matrix.ext fun i j => by simp [h])
  exact lt_of_lt_of_le (v.pos_iff.2 h) (le_nrm v X i j)

theorem lt_self_mul {a b : ℤᵐ⁰} (ha : 0 < a) (hb : b < 1) : a * b < a := by
  simpa using mul_lt_mul_of_pos_left hb ha

theorem pow_lt_one_s {r : ℤᵐ⁰} (hr : r < 1) (n : ℕ) : r ^ (n + 1) < 1 := by
  induction n with
  | zero => simpa using hr
  | succ n ih => rw [pow_succ]; exact lt_of_le_of_lt (mul_le_mul' ih.le le_rfl) (by rwa [one_mul])

theorem one_lt_pow_s {r : ℤᵐ⁰} (hr : 1 < r) (n : ℕ) : 1 < r ^ (n + 1) := by
  induction n with
  | zero => simpa using hr
  | succ n ih => rw [pow_succ]; exact lt_of_lt_of_le ih (by simpa using mul_le_mul' (le_refl (r ^ (n + 1))) hr.le)

theorem pow_lt_pow_s {s c : ℤᵐ⁰} (h : s < c) (n : ℕ) : s ^ (n + 1) < c ^ (n + 1) := by
  have hc0 : 0 < c := lt_of_le_of_lt zero_le h
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_succ c]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl h.le) (mul_lt_mul_of_pos_right ih hc0)

theorem v_root_one {μ : L} {n : ℕ} (hn : n ≠ 0) (h : μ ^ n = 1) : v μ = 1 := by
  have e : v μ ^ n = 1 := by rw [← v.map_pow, h, v.map_one]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases lt_trichotomy (v μ) 1 with h1 | h1 | h1
  · exact absurd e (pow_lt_one_s h1 k).ne
  · exact h1
  · exact absurd e (one_lt_pow_s h1 k).ne'

theorem key [Nonempty ι] {X : Matrix ι ι L} (k : ℕ) (hX : X ≠ 0) (hn : ((k + 1 : ℕ) : L) ≠ 0)
    (hpow : (1 + X) ^ (k + 1) = 1)
    (hb : ∀ m ∈ Finset.range k, nrm v ((k + 1).choose (m + 2) • X ^ (m + 2)) < v ((k + 1 : ℕ) : L) * nrm v X) :
    False := by
  have hB : 0 < v ((k + 1 : ℕ) : L) * nrm v X := mul_pos (v.pos_iff.2 hn) (nrm_pos v hX)
  have e := binom X k
  rw [hpow] at e
  have h0 : ∑ m ∈ Finset.range k, (k + 1).choose (m + 2) • X ^ (m + 2) + (k + 1) • X = 0 := by
    simpa using e.symm
  have e2 : (k + 1) • X = -∑ m ∈ Finset.range k, (k + 1).choose (m + 2) • X ^ (m + 2) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  obtain ⟨i, j, hij⟩ := exists_max v X
  have h1 : v ((k + 1 : ℕ) : L) * nrm v X ≤ nrm v ((k + 1) • X) := by
    rw [← hij, ← v.map_mul]
    have := le_nrm v ((k + 1) • X) i j
    rwa [Matrix.smul_apply, nsmul_eq_mul] at this
  have h2 := nrm_sum_lt v _ _ hB hb
  rw [← nrm_neg, ← e2] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h1 h2)

theorem v_eq_one {p n : ℕ} (hp : p.Prime) (hp1 : v (p : L) < 1) (hn : ¬ p ∣ n) : v (n : L) = 1 := by
  refine le_antisymm (valuation_natCast_le_one₁₀ v n) ?_
  by_contra hlt; push Not at hlt
  have hc : Nat.Coprime n p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have e : ((n.gcd p : ℕ) : ℤ) = n * n.gcdA p + p * n.gcdB p := Nat.gcd_eq_gcd_ab n p
  rw [hc.gcd_eq_one, Nat.cast_one] at e
  have e' : (1 : L) = (n : L) * (n.gcdA p : L) + (p : L) * (n.gcdB p : L) := by
    have := congrArg (fun z : ℤ => (z : L)) e; push_cast at this; exact this
  have : v (1 : L) < 1 := by
    rw [e']
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
    · rw [v.map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl (valuation_intCast_le_one₆ v _)) (by rw [mul_one]; exact hlt)
    · rw [v.map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl (valuation_intCast_le_one₆ v _)) (by rw [mul_one]; exact hp1)
  simp at this

theorem nrm_pow_sub (X : Matrix ι ι L) (hX : nrm v X ≤ 1) (n : ℕ) : nrm v ((1 + X) ^ n - 1) ≤ nrm v X := by
  induction n with
  | zero => rw [pow_zero, sub_self, nrm_zero]; exact zero_le
  | succ n ih =>
    have e : (1 + X) ^ (n + 1) - 1 = ((1 + X) ^ n - 1) + ((1 + X) ^ n - 1) * X + X := by
      rw [pow_succ, mul_add, mul_one, sub_mul, one_mul]; abel
    rw [e]
    refine (nrm_add v _ _).trans (max_le ((nrm_add v _ _).trans (max_le ih ?_)) le_rfl)
    exact (nrm_mul v _ _).trans ((mul_le_mul' ih hX).trans (le_of_eq (mul_one _)))

open Polynomial in
theorem zeta_bound {p : ℕ} [hp : Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    v (ζ - 1) ^ (p - 1) ≤ v (p : L) := by
  have e : (p : L) = ∏ μ ∈ primitiveRoots p L, (1 - μ) := by
    rw [← eval_one_cyclotomic_prime (R := L) (p := p), cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  rw [e, map_prod, ← Nat.totient_prime hp.out, ← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun μ hμ => ?_
  have hμ' : IsPrimitiveRoot μ p := (mem_primitiveRoots hp.out.pos).1 hμ
  obtain ⟨i, -, hi⟩ := hμ'.eq_pow_of_pow_eq_one hζ.pow_eq_one
  rw [← hi, ← geom_sum_mul, v.map_mul, Valuation.map_sub_swap v 1 μ, mul_comm]
  refine (mul_le_mul' le_rfl (v.map_sum_le fun j _ => ?_)).trans (le_of_eq (mul_one _))
  rw [v.map_pow, v_root_one v hp.out.ne_zero hμ'.pow_eq_one, one_pow]

end tors

section tors2
variable {L : Type} [Field L] (v : Valuation L ℤᵐ⁰) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem no_tors [Nonempty ι] {p : ℕ} (hp : p.Prime) (hch : ∀ n : ℕ, n ≠ 0 → (n : L) ≠ 0) (hp1 : v (p : L) < 1)
    {c : ℤᵐ⁰} (hc : c ≤ 1) (hcp : c ^ (p - 1) ≤ v (p : L)) :
    ∀ m : ℕ, ∀ X : Matrix ι ι L, nrm v X < c → 0 < m → (1 + X) ^ m = 1 → X = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro X hX hm hpow
  have hr1 : nrm v X ≤ 1 := hX.le.trans hc
  by_cases hpm : p ∣ m
  · obtain ⟨m1, rfl⟩ := hpm
    have hm1 : 0 < m1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1 + X) ^ m1 - 1 := ⟨_, rfl⟩
    have hZn : nrm v Z ≤ nrm v X := hZ ▸ nrm_pow_sub v X hr1 m1
    have hZ1 : 1 + Z = (1 + X) ^ m1 := by rw [hZ]; abel
    have hZp : (1 + Z) ^ p = 1 := by rw [hZ1, ← pow_mul, mul_comm]; exact hpow
    have hZ0 : Z = 0 := by
      by_contra hZ0
      have hs0 : 0 < nrm v Z := nrm_pos v hZ0
      have hsc : nrm v Z < c := lt_of_le_of_lt hZn hX
      have hs1 : nrm v Z < 1 := lt_of_lt_of_le hsc hc
      obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
      subst hk
      have hk1 : 1 ≤ k := by have := hp.two_le; omega
      have hvp : 0 < v ((k + 1 : ℕ) : L) := v.pos_iff.2 (hch _ (by omega))
      refine key v k hZ0 (hch _ (by omega)) hZp fun j hj => ?_
      rw [Finset.mem_range] at hj
      by_cases hjk : j + 2 < k + 1
      · obtain ⟨t, ht⟩ := hp.dvd_choose_self (k := j + 2) (by omega) hjk
        have hvc : v (((k + 1).choose (j + 2) : ℕ) : L) ≤ v ((k + 1 : ℕ) : L) := by
          rw [ht, Nat.cast_mul, v.map_mul]; exact (mul_le_mul' le_rfl (valuation_natCast_le_one₁₀ v t)).trans (le_of_eq (mul_one _))
        calc nrm v ((k + 1).choose (j + 2) • Z ^ (j + 2))
            ≤ v (((k + 1).choose (j + 2) : ℕ) : L) * nrm v (Z ^ (j + 2)) := nrm_nsmul v _ _
          _ ≤ v ((k + 1 : ℕ) : L) * nrm v Z ^ (j + 2) := mul_le_mul' hvc (nrm_pow_le v Z (j + 1))
          _ < v ((k + 1 : ℕ) : L) * nrm v Z := by
            refine mul_lt_mul_of_pos_left ?_ hvp
            rw [pow_succ']; exact lt_self_mul hs0 (pow_lt_one_s hs1 j)
      · have hj2 : j + 2 = k + 1 := by omega
        rw [hj2, Nat.choose_self, one_smul]
        calc nrm v (Z ^ (k + 1)) ≤ nrm v Z ^ (k + 1) := nrm_pow_le v Z k
          _ = nrm v Z ^ k * nrm v Z := pow_succ _ _
          _ < v ((k + 1 : ℕ) : L) * nrm v Z := by
            refine mul_lt_mul_of_pos_right ?_ hs0
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            exact lt_of_lt_of_le (pow_lt_pow_s hsc k') (by simpa using hcp)
    exact ih m1 (by have := hp.two_le; nlinarith) X hX hm1 (by rw [← hZ1, hZ0, add_zero])
  · by_contra hX0
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hv : v ((k + 1 : ℕ) : L) = 1 := v_eq_one v hp hp1 hpm
    have hr0 : 0 < nrm v X := nrm_pos v hX0
    have hr : nrm v X < 1 := lt_of_lt_of_le hX hc
    refine key v k hX0 (hch _ (by omega)) hpow fun j _ => ?_
    rw [hv, one_mul]
    calc nrm v ((k + 1).choose (j + 2) • X ^ (j + 2))
        ≤ v (((k + 1).choose (j + 2) : ℕ) : L) * nrm v (X ^ (j + 2)) := nrm_nsmul v _ _
      _ ≤ 1 * nrm v X ^ (j + 2) := mul_le_mul' (valuation_natCast_le_one₁₀ v _) (nrm_pow_le v X (j + 1))
      _ < nrm v X := by rw [one_mul, pow_succ']; exact lt_self_mul hr0 (pow_lt_one_s hr j)

end tors2
end ArtinGaloisProofs.ExtendedLevelNeat
