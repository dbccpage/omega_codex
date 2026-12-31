import Mathlib
namespace ArtinAllFields.EF.MC.TriangularWords
open IsLocalRing Matrix
variable {R A : Type} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A] {π : R} (hπ : π ∈ maximalIdeal R) {N : ℕ}

variable (N π) in
def uni : Matrix (Fin N) (Fin N) R := 1 + of fun i k => if i < k then π else 0

theorem uni_pow (p : ℕ) [Fact p.Prime] [CharP R p] [Nonempty (Fin N)] : uni π N ^ p ^ N = 1 := by
  rw [uni, add_pow_char_pow_of_commute p _ (.one_left _), one_pow, add_eq_left]
  refine pow_eq_zero_of_le (Nat.lt_pow_self (Nat.Prime.one_lt Fact.out)).le ?_
  have := aeval_self_charpoly (of fun i k : Fin N => if i < k then π else 0)
  rw [charpoly_of_isUpperTriangular _ fun i k h => by exact if_neg (lt_asymm h)] at this
  simpa using this

theorem tri_mem {G : Submonoid (Matrix (Fin N) (Fin N) R)} (t : {e : Fin N × Fin N // e.1 ≤ e.2} → R) (h : ∀ e, 1 + single e.1.1 e.1.2 (t e) ∈ G) (s) :
    1 + ∑ e ∈ s, single e.1.1 e.1.2 (t e) ∈ G := by
  induction s using Finset.induction_on_max_value (fun e : {e : Fin N × Fin N // e.1 ≤ e.2} => toLex e.1) with
  | empty => simp
  | insert a s n le ih =>
    convert mul_mem (h a) ih using 1
    rw [Finset.sum_insert n, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum, Finset.sum_eq_zero (f := fun e => _ * _) fun e he => ?_]
    · abel
    refine single_mul_single_of_ne _ _ _ _ (fun h => n ?_) _
    have := Prod.Lex.toLex_le_toLex.1 (le e he); have := a.2; have := e.2
    rwa [show a = e by ext <;> omega]

include hπ
theorem exists_inv {e : A} (he : e * e = e) : ∃ t ∈ maximalIdeal R, (1 + π • e) * (1 + t • e) = 1 ∧ (1 + t • e) * (1 + π • e) = 1 := by
  obtain ⟨u, hu⟩ := (isUnit_one_sub_self_of_mem_nonunits (-π) (neg_mem hπ)).exists_right_inv
  refine ⟨-u * π, Ideal.mul_mem_left _ _ hπ, ?_, ?_⟩ <;> simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he] <;>
    linear_combination (norm := module) (-π * hu) • e

theorem line_left {G : Submonoid A} {e n : A} (he : e * e = e) (hG : ∀ t ∈ maximalIdeal R, 1 + t • e ∈ G) (nn : n * n = 0) (ne : n * e = 0)
    (h : ∀ r : R, 1 + r • n ∈ G) (r : R) : 1 + r • π • (e * n) ∈ G := by
  obtain ⟨t, ht, inv, -⟩ := exists_inv hπ he
  convert mul_mem (mul_mem (hG π hπ) (mul_mem (h r) (hG t ht))) (h (-r)) using 1
  rw [show (1 + r • n) * (1 + t • e) = (1 + t • e) + r • n by rw [add_mul]; simp [mul_add, ne], mul_add (1 + π • e), inv]
  simp [add_mul, mul_add, mul_assoc, nn]; module

theorem line_right {G : Submonoid A} {e n : A} (he : e * e = e) (hG : ∀ t ∈ maximalIdeal R, 1 + t • e ∈ G) (nn : n * n = 0) (ne : e * n = 0)
    (h : ∀ r : R, 1 + r • n ∈ G) (r : R) : 1 + r • π • (n * e) ∈ G :=
  line_left (G := G.op) (e := .op e) (n := .op n) hπ (congrArg MulOpposite.op he) hG (congrArg MulOpposite.op nn) (congrArg MulOpposite.op ne) h r

theorem single_mem (p : ℕ) [Fact p.Prime] [CharP R p] {G : Submonoid (Matrix (Fin N) (Fin N) R)} (hu : uni π N ∈ G)
    (hd : ∀ d, ∀ t ∈ maximalIdeal R, 1 + t • diagonal d ∈ G) {i k : Fin N} (le : i ≤ k) (r : R) : 1 + single i k (π ^ 4 * r) ∈ G := by
  have hs (i : Fin N) := hd (Pi.single i 1)
  simp only [diagonal_single] at hs
  obtain rfl | lt := le.eq_or_lt
  · simpa using hs i _ (Ideal.mul_mem_right r _ (Ideal.pow_mem_of_mem _ hπ 4 four_pos))
  have : Nonempty (Fin N) := ⟨i⟩
  have tu : (uni π N).BlockTriangular id := blockTriangular_one.add fun i k h => if_neg (lt_asymm h)
  obtain ⟨v, hv, tv, vu⟩ : ∃ v ∈ G, v.BlockTriangular id ∧ v * uni π N = 1 :=
    ⟨_, pow_mem hu (p ^ N - 1), tu.pow _, by rw [pow_sub_one_mul (NeZero.ne _), uni_pow]⟩
  let P : Matrix (Fin N) (Fin N) R := diagonal fun j => if j ≤ i then 1 else 0
  have PP : P * P = P := by simp +contextual [P]
  have tP {m : Matrix (Fin N) (Fin N) R} (h : m.BlockTriangular id) : P * m * P = m * P := by
    ext a b; simp only [P, mul_diagonal, diagonal_mul]; split_ifs <;> simp; exact (h (show b < a by omega)).symm
  have v1 : v i i = 1 := by
    have := congrFun₂ vu i i
    rw [mul_apply, Fintype.sum_eq_single i fun j n => n.lt_or_gt.elim (fun h => by simp [tv h]) fun h => by simp [tu h]] at this
    simpa [uni] using this
  have ik : (v * P * uni π N - P) i k = π := by
    rw [Matrix.sub_apply, mul_apply, Fintype.sum_eq_single i fun j n => n.lt_or_gt.elim (fun h => by simp [P, tv h]) fun h => by simp [P, h.not_ge]]
    simp [P, v1, uni, lt, lt.ne]
  have nP : (v * P * uni π N - P) * P = 0 := by rw [sub_mul, mul_assoc v, mul_assoc v, tP tu, ← mul_assoc, vu, PP, one_mul, sub_self]
  have Pn : P * (v * P * uni π N - P) = v * P * uni π N - P := by simp only [mul_sub, ← mul_assoc, tP tv, PP]
  have c (t : R) : v * (1 + t • P) * uni π N = 1 + t • P + t • (v * P * uni π N - P) := by simp [mul_add, add_mul, vu, smul_sub]
  generalize v * P * uni π N - P = n at ik nP Pn c
  have z {m} (h : P * m = m) : n * m = (0 : Matrix (Fin N) (Fin N) R) := by rw [← h, ← mul_assoc, nP, zero_mul]
  have ne := z (m := single i i 1) (by ext a b; by_cases h : i = a <;> simp [P, h])
  have := line_right hπ (e := single k k 1) (by simp) (hs k) (by simp [-single_mul_mul_single, mul_assoc, ← mul_assoc n, ne]) (by simp [← mul_assoc, lt.ne'])
    (line_left hπ (n := π • n) (by simp) (hs i) (by simp [z Pn]) (by simp [ne]) fun r => by
      obtain ⟨t, ht, inv, -⟩ := exists_inv (Ideal.mul_mem_left _ r hπ) PP
      have : v * (1 + (r * π) • P) * uni π N * (1 + t • P) ∈ G := mul_mem (mul_mem (mul_mem hv (hd _ _ (Ideal.mul_mem_left _ r hπ))) hu) (hd _ t ht)
      rw [c, add_mul, inv] at this; simpa [mul_add, nP, mul_smul] using this) r
  convert this using 2
  simp [ik]; congr 1; ring

end ArtinAllFields.EF.MC.TriangularWords
