import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.AvatarFiniteOrderLimit
open Topology Filter IsUltrametricDist

section roots
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_ge (l : ℕ) (hl : l.Prime) : (p : ℝ)⁻¹ ≤ ‖(l : PadicAlgCl p)‖ := by
  have e : ‖(l : PadicAlgCl p)‖ = ‖(l : ℚ_[p])‖ := by
    rw [← PadicAlgCl.norm_extends]; congr 1
  rw [e]
  by_cases h : l = p
  · subst h; rw [Padic.norm_p]
  · have h1 : ‖(l : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
      ((Nat.coprime_primes (Fact.out) hl).2 (Ne.symm h))
    rw [h1]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

theorem norm_eq_one_of_pow {u : PadicAlgCl p} {m : ℕ} (hm : 0 < m) (hu : u ^ m = 1) : ‖u‖ = 1 := by
  have : ‖u‖ ^ m = 1 := by rw [← norm_pow, hu, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) hm.ne').1 this

theorem norm_geom_le {u : PadicAlgCl p} (hu : ‖u‖ = 1) (k : ℕ) : ‖∑ i ∈ Finset.range k, u ^ i‖ ≤ 1 :=
  norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [norm_pow, hu, one_pow]

theorem eq_one_of_prime {v : PadicAlgCl p} {l : ℕ} (hl : l.Prime) (hv : v ^ l = 1)
    (hn : ‖v - 1‖ < (p : ℝ)⁻¹) : v = 1 := by
  by_contra hne
  set y := v - 1 with hy
  have hs : 0 < ‖y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hy1 : ‖y‖ ≤ 1 := (hn.trans_le hp1).le
  have hexp : (1 + y) ^ l = ∑ i ∈ Finset.range (l + 1), y ^ i * (l.choose i : PadicAlgCl p) := by
    rw [add_comm, add_pow]; simp
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by have := hl.pos; omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hexp
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, pow_one,
    Nat.choose_one_right] at hexp
  have hQ : ∑ i ∈ Finset.range k, y ^ (i + 1 + 1) * ((k + 1).choose (i + 1 + 1) : PadicAlgCl p) =
      y ^ 2 * ∑ i ∈ Finset.range k, y ^ i * ((k + 1).choose (i + 1 + 1) : PadicAlgCl p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h1 : (1 + y) = v := by rw [hy]; ring
  rw [h1, hv, hQ] at hexp
  have hlin : y * ((k + 1 : ℕ) : PadicAlgCl p) = -(y ^ 2 * ∑ i ∈ Finset.range k,
      y ^ i * ((k + 1).choose (i + 1 + 1) : PadicAlgCl p)) := by
    linear_combination -hexp
  have hQn : ‖∑ i ∈ Finset.range k, y ^ i * ((k + 1).choose (i + 1 + 1) : PadicAlgCl p)‖ ≤ 1 :=
    norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hy1) (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one _ _)
  have hb := congrArg norm hlin
  rw [norm_neg, norm_mul, norm_mul, norm_pow] at hb
  have hl' := norm_prime_ge (p := p) (k + 1) hl
  have : ‖y‖ * ‖((k + 1 : ℕ) : PadicAlgCl p)‖ ≤ ‖y‖ ^ 2 := by
    rw [hb]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 2) hQn
  have : ‖((k + 1 : ℕ) : PadicAlgCl p)‖ ≤ ‖y‖ := by
    rw [sq] at this; exact le_of_mul_le_mul_left this hs
  linarith

theorem root_eq_one {u : PadicAlgCl p} {m : ℕ} (hm : 0 < m) (hu : u ^ m = 1)
    (hn : ‖u - 1‖ < (p : ℝ)⁻¹) : u = 1 := by
  by_contra hne
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hu⟩
  set d := orderOf u with hd
  have hd0 : 0 < d := hfin.orderOf_pos
  have hd1 : d ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hd1
  obtain ⟨e, he⟩ := hld
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hel : e < d := by
    rw [he]; have := hl.two_le; nlinarith
  have hv : (u ^ e) ^ l = 1 := by rw [← pow_mul, mul_comm, ← he, hd, pow_orderOf_eq_one]
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_pow hm hu
  have hvn : ‖u ^ e - 1‖ ≤ ‖u - 1‖ := by
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_geom_le hu1 e)
  have := eq_one_of_prime hl hv (hvn.trans_lt hn)
  exact pow_ne_one_of_lt_orderOf he0.ne' hel this

end roots

section gl1
variable {R : Type} [CommRing R]

theorem glOne_val_mul (a b : GL (Fin 1) R) : (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem glOne_val_one : (1 : GL (Fin 1) R).val 0 0 = 1 := by
  rw [Units.val_one, Matrix.one_apply_eq]

theorem glOne_val_pow (a : GL (Fin 1) R) (m : ℕ) : (a ^ m).val 0 0 = a.val 0 0 ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, glOne_val_one]
  | succ m ih => rw [pow_succ, glOne_val_mul, ih, pow_succ]

theorem glOne_ext {a b : GL (Fin 1) R} (h : a.val 0 0 = b.val 0 0) : a = b := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem glOne_eq_one_iff {a : GL (Fin 1) R} : a = 1 ↔ a.val 0 0 = 1 :=
  ⟨fun h => by rw [h, glOne_val_one], fun h => glOne_ext (by rw [h, glOne_val_one])⟩

end gl1
end ArtinGaloisProofs.AvatarFiniteOrderLimit
