import Mathlib.NumberTheory.Bertrand
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

namespace Grand.Pencil
open Finset Matrix
variable {m p k C : ℕ} [Fact p.Prime]

def OnPlane (x : Fin m → ZMod p) (K b : ℤ) (v : Fin m → ℤ) : Prop := |b| ≤ K ∧ (∀ i, |v i| ≤ K) ∧ b = (v · : _ → ZMod p) ⬝ᵥ x

theorem card_plane_le {v : Fin m → ZMod p} {j} (n : v j ≠ 0) (b) : #{x | b = v ⬝ᵥ x} * p ≤ p ^ m := by
  have := card_le_card_of_injOn (s := univ.filter (b = v ⬝ᵥ ·) ×ˢ (univ : Finset (ZMod p))) (t := univ) (fun x => x.1 + Pi.single j x.2) (by simp) <| by
    rintro ⟨x, c⟩ h ⟨y, d⟩ h' e
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod] at h h' e
    obtain rfl : c = d := by simpa [← h.1.out, ← h'.1.out, n] using congrArg (v ⬝ᵥ ·) e
    simpa using e
  simpa using this

theorem eq_zero_of_small {b : ℤ} (l : |b| < p) (h : (b : ZMod p) = 0) : b = 0 := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h) l

theorem exists_sparse (l : 2 * (2 * k + 1) ^ (m + 1) ≤ p) :
    ∃ S : Finset (Fin m → ZMod p), p ^ m ≤ 2 * #S ∧ ∀ x ∈ S, ∀ b v, OnPlane x k b v → v = 0 := by
  let B : Finset (ℤ × (Fin m → ℤ)) := {u ∈ Icc (-k : ℤ) k ×ˢ Fintype.piFinset fun _ => Icc (-k : ℤ) k | u.2 ≠ 0}
  let N := B.biUnion fun u => {x : Fin m → ZMod p | u.1 = (u.2 · : _ → ZMod p) ⬝ᵥ x}
  have kp : k < p := by have := Nat.le_self_pow m.succ_ne_zero (2 * k + 1); grind
  have b : #B ≤ (2 * k + 1) ^ (m + 1) := (card_filter_le ..).trans_eq (by simp [show (k + 1 + k : ℤ).toNat = 2 * k + 1 by omega, pow_succ'])
  have n : #N * p ≤ #B * p ^ m := by
    grw [card_biUnion_le, sum_mul]
    refine sum_le_card_nsmul _ _ _ fun u h => ?_
    simp only [B, mem_filter, mem_product, Fintype.mem_piFinset, mem_Icc, ← abs_le] at h
    obtain ⟨j, n⟩ := Function.ne_iff.1 h.2
    exact card_plane_le (j := j) (fun e => n (eq_zero_of_small ((h.1.2 j).trans_lt (by omega)) e)) _
  refine ⟨Nᶜ, ?_, fun x h b v o => by_contra fun n => mem_compl.1 h (mem_biUnion.2 ⟨(b, v), ?_, by simpa using o.2.2⟩)⟩
  · have : 2 * #N ≤ p ^ m := Nat.le_of_mul_le_mul_right (c := p) (by grw [mul_assoc, n, b, ← mul_assoc, l, mul_comm]) (by omega)
    simp [card_compl]; omega
  · simpa only [B, mem_filter, mem_product, Fintype.mem_piFinset, mem_Icc, ← abs_le] using ⟨⟨o.1, o.2.1⟩, n⟩

variable {x : Fin m → ZMod p} (pos : 0 < m) (kp : k < p) (l : p < C * k ^ (m + 1)) (h : ∀ b v, OnPlane x (m * k : ℕ) b v → v = 0)

include pos kp l h in
theorem exists_off {u : Fin m → ℤ} (n : u ≠ 0) : ∃ b v, OnPlane x (C * k) b v ∧ u ⬝ᵥ v ≠ 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, pos⟩⟩
  obtain ⟨j, top⟩ := Finite.exists_max fun i => |u i|
  have uj : 0 < |u j| := let ⟨i, n⟩ := Function.ne_iff.1 n; (abs_pos.2 n).trans_le (top i)
  have kC : (k : ℤ) ≤ C * k := mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by rintro rfl; simp at l))
  have km : (k : ℤ) ≤ (m * k : ℕ) := mod_cast Nat.le_mul_of_pos_left _ pos
  obtain ⟨⟨a, y⟩, s, ⟨a', y'⟩, s', ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (t := univ)
    (s := range k ×ˢ Fintype.piFinset fun i => range ((if i = j then C else 1) * k)) (f := fun u => u.1 - (u.2 · : _ → ZMod p) ⬝ᵥ x)
    (by simp only [card_product, Fintype.card_piFinset, card_range, prod_mul_distrib]; simpa [pow_succ', mul_left_comm] using l) (by simp)
  simp only [mem_product, Fintype.mem_piFinset, mem_range] at s s'
  set v : Fin m → ℤ := fun i => y i - y' i with hv
  have b : |(a - a' : ℤ)| ≤ k := by grind
  have c (i) : |v i| ≤ ((if i = j then C else 1) * k : ℕ) := by have := s.2 i; have := s'.2 i; simp only [hv, abs_le]; omega
  have e : ((a - a' : ℤ) : ZMod p) = (v · : _ → ZMod p) ⬝ᵥ x := by
    simp only [dotProduct, hv, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib] at e ⊢; linear_combination e
  refine ⟨_, v, ⟨b.trans kC, fun i => (c i).trans (by split_ifs <;> simp [kC]), e⟩, fun z => ?_⟩
  have vj : |v j| ≤ (m * k : ℕ) := le_of_mul_le_mul_left (a := |u j|) (by
    rw [dotProduct, ← add_sum_erase _ _ (mem_univ j), add_eq_zero_iff_eq_neg] at z
    grw [← abs_mul, z, abs_neg, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (|u j| * k) fun i n => ?_, card_le_univ]
    · simp [mul_left_comm]
    · grw [abs_mul, top i, c i, ite_eq_right (ne_of_mem_erase n), one_mul]) uj
  have z := h _ v ⟨b.trans km, fun i => if n : i = j then n ▸ vj else (c i).trans (by simpa [n] using km), e⟩
  have := eq_zero_of_small (p := p) (b.trans_lt (by omega)) (by rw [e, z]; simp)
  exact ne (Prod.ext (by omega) (funext fun i => by simpa [hv, sub_eq_zero] using congrFun z i))

include pos kp l h in
theorem exists_rows (s : Finset (Fin m)) : ∃ A : Matrix (Fin m) (Fin m) ℤ, A.det ≠ 0 ∧ ∀ i ∈ s, ∃ b, OnPlane x (C * k) b (A i) := by
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert i s n ih =>
    obtain ⟨A, d, o⟩ := ih
    have e (v) : (A.updateRow i v).det = Aᵀ.adjugate i ⬝ᵥ v := by rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec]; rfl
    obtain ⟨b, v, a, z⟩ := exists_off pos kp l h (u := Aᵀ.adjugate i) fun z => d (by simpa [z] using e (A i))
    refine ⟨A.updateRow i v, by rwa [e], forall_mem_insert .. |>.2 ⟨⟨b, by simpa⟩, fun j t => ?_⟩⟩
    rw [updateRow_ne (by grind)]; exact o j t

variable (K : Type) [Field K] [CharZero K]

def Spanned (B : ℝ) (y : Fin m → K) : Prop := ∃ (A : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ), A.det ≠ 0 ∧ (∀ i j, |(A i j : ℝ)| ≤ B) ∧
  (∀ i, |(b i : ℝ)| ≤ B) ∧ A.map (↑) *ᵥ y = (b · : _ → K)

variable {K} in
omit [CharZero K] in
theorem det_mul_of_mulVec {A : Matrix (Fin m) (Fin m) ℤ} {b : Fin m → ℤ} {y : Fin m → K} (e : A.map (↑) *ᵥ y = (b · : _ → K)) (i) :
    A.det * y i = (A.adjugate *ᵥ b) i := by
  have := (Int.castRingHom K).map_mulVec A.adjugate b i
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate] at this
  refine .trans ?_ this.symm
  change _ = ((A.map (↑) : Matrix _ _ K).adjugate *ᵥ (b ·)) i
  rw [← e, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Int.cast_det]; rfl

include pos in
theorem exists_planes : ∃ C : ℝ, ∀ (K : Type) [Field K] [CharZero K], ∀ X ≥ (1 : ℝ),
    ∃ Y : Finset (Fin m → K), X ^ ((m + 1) * m) < #Y ∧ ∀ y ∈ Y, Spanned K (C * X) y := by
  obtain ⟨C, c⟩ := exists_gt (4 * (2 * m + 1) ^ (m + 1))
  refine ⟨C * (m.factorial * C ^ m + 2), fun K _ _ X one => ?_⟩
  classical
  obtain ⟨k, k₁, k₂, k₃⟩ : ∃ k : ℕ, X ≤ k ∧ m.factorial * C ^ m < k ∧ k ≤ (m.factorial * C ^ m + 2) * X := by
    have : (0 : ℝ) ≤ m.factorial * C ^ m := by positivity
    refine ⟨m.factorial * C ^ m + ⌈X⌉₊, ?_, by simp; linarith, ?_⟩ <;> push_cast <;> nlinarith [Nat.le_ceil X, Nat.ceil_lt_add_one (zero_le_one.trans one)]
  have k₀ : 0 < k := by omega
  obtain ⟨p, prime, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (2 * (m * k) + 1) ^ (m + 1)) (by positivity)
  have := Fact.mk prime
  have p₃ : 2 * k ^ (m + 1) < p := lt_of_le_of_lt (by gcongr; nlinarith) p₁
  have p₄ : p < C * k ^ (m + 1) := calc
    p ≤ 2 * (2 * ((2 * m + 1) * k) ^ (m + 1)) := p₂.trans (by gcongr; nlinarith)
    _ < _ := by rw [mul_pow]; nlinarith [pow_pos k₀ (m + 1)]
  obtain ⟨S, s, h⟩ := exists_sparse p₁.le
  have key (x) (n : x ∈ S) : ∃ (y : Fin m → K) (d : ℤ) (u : Fin m → ℤ), Spanned K (C * (m.factorial * C ^ m + 2) * X) y ∧ (d : ZMod p) ≠ 0 ∧
      (∀ i, d * y i = u i) ∧ ∀ i, d * x i = u i := by
    obtain ⟨A, d, o⟩ := exists_rows pos (by have := Nat.le_self_pow m.succ_ne_zero k; grind) p₄ (h x n) univ
    choose b o using fun i => o i (mem_univ i)
    obtain ⟨y, e⟩ := (mulVec_surjective_iff_isUnit (A := A.map ((↑) : ℤ → K))).2
      ((isUnit_iff_isUnit_det _).2 (Int.cast_det (R := K) A ▸ .mk0 _ (Int.cast_ne_zero.2 d))) (b ·)
    have B {a : ℤ} (l : |a| ≤ C * k) : |(a : ℝ)| ≤ C * (m.factorial * C ^ m + 2) * X := by grw [mul_assoc, ← k₃]; exact_mod_cast l
    refine ⟨y, A.det, _, ⟨A, b, d, fun i j => B ((o i).2.1 j), fun i => B (o i).1, e⟩, fun z => d (eq_zero_of_small ?_ z), det_mul_of_mulVec e,
      det_mul_of_mulVec (funext fun i => (o i).2.2.symm)⟩
    refine (det_le (abv := AbsoluteValue.abs) fun i => (o i).2.1).trans_lt ?_
    simp only [Fintype.card_fin, nsmul_eq_mul]; norm_cast
    grw [mul_pow, ← mul_assoc, k₂.le, ← pow_succ']; omega
  choose! y d u sp n e e' using key
  refine ⟨S.image y, ?_, forall_mem_image.2 sp⟩
  rw [card_image_of_injOn fun x a x' a' q => funext fun i => ?_]
  · grw [k₁]; norm_cast
    have := Nat.pow_lt_pow_left p₃ pos.ne'
    grw [mul_pow, ← Nat.le_self_pow pos.ne' 2, ← pow_mul] at this; omega
  have : d x' * u x i = d x * u x' i := Int.cast_injective (α := K) (by push_cast; rw [← e x a, ← e x' a', q]; ring)
  have := congrArg (Int.cast (R := ZMod p)) this
  push_cast at this
  rwa [← e' x a, ← e' x' a', mul_left_comm, mul_right_inj' (n x a), mul_right_inj' (n x' a')] at this

end Grand.Pencil
