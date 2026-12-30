import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Binomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
set_option autoImplicit false

open Polynomial

namespace ArtinGaloisProofs.UnramifiedRepresentationExistence
noncomputable section

section Orth
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] {S : Finset K} {e : K → R}

theorem orth_mul (h0 : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → e c * e d = 0) (h1 : ∀ c ∈ S, e c * e c = e c)
    (α β : K → K) (y : K → R) :
    (∑ c ∈ S, α c • e c) * (∑ d ∈ S, β d • (e d * y d)) = ∑ c ∈ S, (α c * β c) • (e c * y c) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.sum_eq_single c (fun d hd hdc => by
      rw [smul_mul_smul_comm, ← mul_assoc, h0 c hc d hd (Ne.symm hdc), zero_mul, smul_zero])
    (fun h => absurd hc h), smul_mul_smul_comm, ← mul_assoc, h1 c hc]

end Orth

section Binom
variable {K : Type*} [Field K] [CharZero K]

def bp (M : ℕ) (s : K) : K[X] := ∑ j ∈ Finset.range M, C (Ring.choose s j) * X ^ j

theorem coeff_bp_eq_choose (M : ℕ) (s : K) (j : ℕ) : (bp M s).coeff j = if j < M then Ring.choose s j else 0 := by
  simp only [bp, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem X_pow_dvd_bp_mul_sub_bp_add (M : ℕ) (s t : K) : X ^ M ∣ bp M s * bp M t - bp M (s + t) := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_mul, coeff_bp_eq_choose, if_pos hd, Ring.add_choose_eq d (Commute.all s t), sub_eq_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := Finset.mem_antidiagonal.1 hx
  rw [coeff_bp_eq_choose, coeff_bp_eq_choose, if_pos (by omega), if_pos (by omega)]

theorem bp_natCast_eq_sum (M n : ℕ) : bp M (n : K) = ∑ j ∈ Finset.range M, C ((n.choose j : ℕ) : K) * X ^ j := by
  simp only [bp, Ring.choose_natCast]

theorem bp_zero_eq_one (m : ℕ) : bp (m + 2) (0 : K) = 1 := by
  have := bp_natCast_eq_sum (K := K) (m + 2) 0
  rw [Nat.cast_zero] at this
  rw [this, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by simp]
  simp

theorem bp_one_eq_one_add_X (m : ℕ) : bp (m + 2) (1 : K) = 1 + X := by
  have := bp_natCast_eq_sum (K := K) (m + 2) 1
  rw [Nat.cast_one] at this
  rw [this, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp]
  simp [add_comm]

end Binom


section Main
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [DecidableEq K] {m : ℕ}

theorem charpoly_dvd_prod_roots_pow (A : Matrix (Fin m) (Fin m) K) :
    A.charpoly ∣ ∏ c ∈ A.charpoly.roots.toFinset, (X - C c) ^ (m + 2) := by
  have hc := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A)
    (splits_iff_card_roots.1 (IsAlgClosed.splits _))
  conv_lhs => rw [← hc]
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun c _ => pow_dvd_pow _ ?_
  have h1 := Multiset.count_le_card c A.charpoly.roots
  have h2 := card_roots' A.charpoly
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
  omega

theorem isCoprime_X_sub_C_pow_of_ne {M : ℕ} {c d : K} (h : c ≠ d) : IsCoprime ((X - C c) ^ M) ((X - C d) ^ M) :=
  (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit).pow

theorem E_ex {M : ℕ} (S : Finset K) (c : K) (_hc : c ∈ S) : ∃ E : K[X], (X - C c) ^ M ∣ E - 1 ∧
    ∀ d ∈ S, d ≠ c → (X - C d) ^ M ∣ E := by
  have : IsCoprime ((X - C c) ^ M) (∏ d ∈ S.erase c, (X - C d) ^ M) :=
    IsCoprime.prod_right fun d hd => isCoprime_X_sub_C_pow_of_ne (Finset.ne_of_mem_erase hd).symm
  obtain ⟨u, v, h⟩ := this
  refine ⟨v * ∏ d ∈ S.erase c, (X - C d) ^ M, ⟨-u, by linear_combination h⟩, fun d hd hdc => ?_⟩
  exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hdc, hd⟩)) _

theorem alg_ex (A : Matrix (Fin m) (Fin m) K) (h0 : ∀ c, A.charpoly.IsRoot c → c ≠ 0) :
    ∃ (S : Finset K) (Ψ : (K → K) → K → Matrix (Fin m) (Fin m) K),
      (∀ c ∈ S, A.charpoly.IsRoot c) ∧
      (∀ χ₁ χ₂ s t, Ψ χ₁ s * Ψ χ₂ t = Ψ (fun c => χ₁ c * χ₂ c) (s + t)) ∧
      (∀ χ, (∀ c ∈ S, χ c = 1) → Ψ χ 0 = 1) ∧
      (∀ χ, (∀ c ∈ S, χ c = c) → Ψ χ 1 = A) ∧
      (∃ (M : ℕ) (B : K → ℕ → Matrix (Fin m) (Fin m) K), ∀ χ s,
        Ψ χ s = ∑ c ∈ S, ∑ j ∈ Finset.range M, (χ c * Ring.choose s j) • B c j) := by
  set M := m + 2 with hM
  set S := A.charpoly.roots.toFinset with hS
  set Q : K[X] := ∏ c ∈ S, (X - C c) ^ M with hQ
  set I : Ideal K[X] := Ideal.span {Q} with hI
  have hφ : ∀ a ∈ I, aeval A a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨r, hr⟩ := charpoly_dvd_prod_roots_pow A
    rw [map_mul, hQ, hr, map_mul, Matrix.aeval_self_charpoly, zero_mul, mul_zero]
  set φ := Ideal.Quotient.liftₐ I (aeval A) hφ with hφdef
  set π : K[X] →ₐ[K] K[X] ⧸ I := Ideal.Quotient.mkₐ K I with hπ
  have hφπ : ∀ a, φ (π a) = aeval A a := fun a => rfl
  have hπ0 : ∀ a : K[X], Q ∣ a → π a = 0 := fun a h =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)
  have hpw : (S : Set K).Pairwise (Function.onFun IsCoprime fun c => (X - C c) ^ M) := fun c _ d _ h => isCoprime_X_sub_C_pow_of_ne h
  have hroot : ∀ c ∈ S, A.charpoly.IsRoot c := fun c hc =>
    (mem_roots (Matrix.charpoly_monic A).ne_zero).1 (Multiset.mem_toFinset.1 hc)
  choose! E hE1 hE2 using fun c (hc : c ∈ S) => E_ex (M := M) S c hc
  set e : K → K[X] ⧸ I := fun c => π (E c) with he
  set y : K → K[X] ⧸ I := fun c => π (X - C c) with hy
  have horth : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → e c * e d = 0 := by
    intro c hc d hd h
    rw [he]; dsimp only; rw [← map_mul]; apply hπ0
    refine Finset.prod_dvd_of_coprime hpw fun x hx => ?_
    by_cases hxc : x = c
    · subst hxc; exact dvd_mul_of_dvd_right (hE2 d hd x hc h) _
    · exact dvd_mul_of_dvd_left (hE2 c hc x hx hxc) _
  have hsum : ∑ c ∈ S, e c = 1 := by
    rw [he]; dsimp only
    rw [← map_sum, ← sub_eq_zero, ← map_one π, ← map_sub]; apply hπ0
    refine Finset.prod_dvd_of_coprime hpw fun x hx => ?_
    rw [← Finset.add_sum_erase _ _ hx, add_sub_right_comm]
    exact dvd_add (hE1 x hx) (Finset.dvd_sum fun c hc =>
      hE2 c (Finset.mem_of_mem_erase hc) x hx (Finset.ne_of_mem_erase hc).symm)
  have hidem : ∀ c ∈ S, e c * e c = e c := by
    intro c hc
    conv_rhs => rw [← mul_one (e c), ← hsum, Finset.mul_sum]
    rw [Finset.sum_eq_single c (fun d hd hdc => horth c hc d hd (Ne.symm hdc)) (fun h => absurd hc h)]
  have hnil : ∀ c ∈ S, e c * y c ^ M = 0 := by
    intro c hc
    rw [he, hy]; dsimp only; rw [← map_pow, ← map_mul]; apply hπ0
    refine Finset.prod_dvd_of_coprime hpw fun x hx => ?_
    by_cases hxc : x = c
    · subst hxc; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (hE2 c hc x hx hxc) _
  set N : K[X] ⧸ I := ∑ d ∈ S, d⁻¹ • (e d * y d) with hN
  have heN : ∀ c ∈ S, e c * N = c⁻¹ • (e c * y c) := by
    intro c hc
    rw [hN, Finset.mul_sum, Finset.sum_eq_single c (fun d hd hdc => by
      rw [mul_smul_comm, ← mul_assoc, horth c hc d hd (Ne.symm hdc), zero_mul, smul_zero])
      (fun h => absurd hc h), mul_smul_comm, ← mul_assoc, hidem c hc]
  have hpow : ∀ c ∈ S, ∀ n : ℕ, e c ^ (n + 1) = e c := by
    intro c hc n
    induction n with
    | zero => rw [zero_add, pow_one]
    | succ n ih => rw [pow_succ, ih, hidem c hc]
  have hNM : N ^ M = 0 := by
    rw [← one_mul (N ^ M), ← hsum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c hc => ?_
    have : e c * N ^ M = (e c * N) ^ M := by rw [mul_pow, hM, hpow c hc]
    rw [this, heN c hc, _root_.smul_pow, mul_pow, hM, hpow c hc, ← hM, hnil c hc, smul_zero]
  have haev : ∀ P : K[X], X ^ M ∣ P → aeval N P = 0 := by
    rintro P ⟨r, rfl⟩
    rw [map_mul, map_pow, aeval_X, hNM, zero_mul]
  have hbp : ∀ s : K, aeval N (bp M s) = ∑ j ∈ Finset.range M, Ring.choose s j • N ^ j := by
    intro s
    simp only [bp, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
  let Ψ : (K → K) → K → Matrix (Fin m) (Fin m) K := fun χ s =>
    φ ((∑ c ∈ S, χ c • e c) * aeval N (bp M s))
  refine ⟨S, Ψ, hroot, ?_, ?_, ?_, ?_⟩
  · intro χ₁ χ₂ s t
    simp only [Ψ]
    rw [← map_mul]
    congr 1
    have hD : (∑ c ∈ S, χ₁ c • e c) * (∑ c ∈ S, χ₂ c • e c) = ∑ c ∈ S, (χ₁ c * χ₂ c) • e c := by
      have := orth_mul horth hidem χ₁ χ₂ (fun _ => 1)
      simp only [mul_one] at this
      exact this
    have hU : aeval N (bp M s) * aeval N (bp M t) = aeval N (bp M (s + t)) := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      exact haev _ (X_pow_dvd_bp_mul_sub_bp_add M s t)
    rw [← hD, ← hU]; ring
  · intro χ hχ
    simp only [Ψ]
    rw [Finset.sum_congr rfl fun c hc => by rw [hχ c hc, one_smul], hsum, one_mul, hM, bp_zero_eq_one,
      map_one, map_one]
  · intro χ hχ
    simp only [Ψ]
    rw [hM, bp_one_eq_one_add_X, map_add, map_one, aeval_X, mul_add, mul_one]
    have hDN : (∑ c ∈ S, χ c • e c) * N = ∑ c ∈ S, e c * y c := by
      rw [hN, orth_mul horth hidem]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hχ c hc, mul_inv_cancel₀ (h0 c (hroot c hc)), one_smul]
    rw [hDN, ← Finset.sum_add_distrib]
    have : ∀ c ∈ S, χ c • e c + e c * y c = e c * π X := by
      intro c hc
      rw [hχ c hc, hy]; dsimp only
      rw [map_sub, mul_sub, show π (C c) = algebraMap K _ c from π.commutes c,
        show c • e c = algebraMap K _ c * e c from Algebra.smul_def c (e c)]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum, one_mul, hφπ, aeval_X]
  · refine ⟨M, fun c j => φ (e c * N ^ j), fun χ s => ?_⟩
    simp only [Ψ]
    rw [hbp, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul]

end Main

end
end ArtinGaloisProofs.UnramifiedRepresentationExistence
