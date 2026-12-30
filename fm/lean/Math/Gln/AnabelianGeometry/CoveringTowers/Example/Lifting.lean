import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Matrix hiding transvection
open Symplectic Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

section Binomial

variable {A : Type*} [Ring A] {x m : A}

theorem exists_one_add_pow_prime (h5 : 5 ≤ p) {k : ℕ} (hx : x ^ 2 = p ^ (k + 1) • m) :
    ∃ y, (1 + x) ^ p = 1 + p • x + p ^ (k + 2) • y := by
  have expand (n : ℕ) : ∃ y, (1 + x) ^ n =
      1 + n • x + n.choose 2 • x ^ 2 + n.choose 3 • (x ^ 2 * x) + x ^ 2 * x ^ 2 * y := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y + y * x + n.choose 3 • 1, ?_⟩
      rw [pow_succ, hy, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, Nat.choose_one_right]
      simp only [sq, mul_add, add_mul, mul_one, one_mul, mul_assoc, smul_mul_assoc, mul_smul_comm]
      module
  obtain ⟨y, hy⟩ := expand p
  obtain ⟨a, ha⟩ := hp.out.dvd_choose_self (k := 2) (by omega) (by omega)
  obtain ⟨b, hb⟩ := hp.out.dvd_choose_self (k := 3) (by omega) (by omega)
  refine ⟨a • m + b • (m * x) + p ^ k • (m * m * y), ?_⟩
  simp only [hy, ha, hb, hx, smul_mul_assoc, mul_smul_comm]
  module

theorem exists_one_add_pow_prime_pow (h5 : 5 ≤ p) (hx : x ^ 2 = p • m) (k : ℕ) :
    ∃ y, (1 + x) ^ p ^ k = 1 + p ^ k • (x + p • y) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := exists_one_add_pow_prime h5 (k := k) (x := p ^ k • (x + p • y))
      (m := p ^ k • (m + x * y + y * x + p • (y * y))) (by
        rw [sq] at hx ⊢
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, hx]
        module)
    exact ⟨y + z, by rw [pow_succ, pow_mul, hy, hz]; module⟩

end Binomial

variable {l : Type*} [Fintype l] [DecidableEq l]

theorem mem_of_rankOne_mem {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {L : Submodule F (Matrix (l ⊕ l) (l ⊕ l) F)} (hL : ∀ v, rankOne v v ∈ L)
    {X : Matrix (l ⊕ l) (l ⊕ l) F} (hX : X * J l F + J l F * Xᵀ = 0) : X ∈ L := by
  have hsymm (S : Matrix (l ⊕ l) (l ⊕ l) F) : (S + Sᵀ) * J l F ∈ L := by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add S T hS hT => rw [transpose_add, add_add_add_comm, add_mul]; exact add_mem hS hT
    | h_std_basis i j a =>
      obtain ⟨v, w, h⟩ : ∃ v w, single i j a = vecMulVec v w :=
        ⟨a • Pi.single i 1, Pi.single j 1, by simp [← single_eq_single_vecMulVec_single]⟩
      convert sub_mem (hL (v + w)) (add_mem (hL v) (hL w)) using 1
      simp only [h, transpose_vecMulVec, rankOne, ← vecMulVec_mul, add_vecMulVec, vecMulVec_add, add_mul]
      abel
  simpa [neg_eq_of_add_eq_zero_left hX, ← two_smul F, mul_assoc, J_squared, L.smul_mem_iff h2]
    using hsymm (X * J l F)

variable (p l) in
noncomputable def reduce : Matrix (l ⊕ l) (l ⊕ l) ℤ_[p] →+* Matrix (l ⊕ l) (l ⊕ l) (ZMod p) :=
  PadicInt.toZMod.mapMatrix

theorem reduce_nsmul (X : Matrix (l ⊕ l) (l ⊕ l) ℤ_[p]) : reduce p l (p • X) = 0 := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem exists_eq_nsmul {X : Matrix (l ⊕ l) (l ⊕ l) ℤ_[p]} (hX : reduce p l X = 0) : ∃ Y, X = p • Y := by
  have h (i j) : (p : ℤ_[p]) ∣ X i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact congr($hX i j)
  choose Y hY using h
  exact ⟨of Y, Matrix.ext fun i j => (hY i j).trans (nsmul_eq_mul ..).symm⟩

theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.2 (Nat.not_dvd_of_pos_of_lt h0 h)

theorem reduce_mul_J_add {X : Matrix (l ⊕ l) (l ⊕ l) ℤ_[p]} {k : ℕ}
    (hX : 1 + p ^ (k + 1) • X ∈ symplecticGroup l ℤ_[p]) :
    reduce p l X * J l _ + J l _ * (reduce p l X)ᵀ = 0 := by
  have h : (p : ℤ_[p]) ^ (k + 1) • (X * J l _ + J l _ * Xᵀ + p • p ^ k • (X * J l _ * Xᵀ)) = 0 := by
    simp only [SymplecticGroup.mem_iff, transpose_add, transpose_one, transpose_smul, mul_add, add_mul,
      one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at hX
    linear_combination (norm := module) hX
  have := congrArg (reduce p l) ((smul_eq_zero.1 h).resolve_left (by simp [hp.out.ne_zero]))
  rw [map_add, reduce_nsmul, map_add, map_mul, map_mul] at this
  simpa [reduce, transpose_map] using this

variable {H : Submonoid (Matrix (l ⊕ l) (l ⊕ l) ℤ_[p])}

variable (H) in
def leadingTerms (k : ℕ) : Submodule (ZMod p) (Matrix (l ⊕ l) (l ⊕ l) (ZMod p)) :=
  let L : AddSubmonoid (Matrix (l ⊕ l) (l ⊕ l) (ZMod p)) :=
    { carrier := {Z | ∃ X, 1 + p ^ (k + 1) • X ∈ H ∧ reduce p l X = Z}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
        refine ⟨X + Y + p • p ^ k • (X * Y), ?_, by rw [map_add, reduce_nsmul, add_zero, map_add]⟩
        convert mul_mem hX hY using 1
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module }
  { L with
    smul_mem' := fun c X hX => by
      rw [← c.natCast_zmod_val, Nat.cast_smul_eq_nsmul]
      exact L.nsmul_mem hX _ }

theorem rankOne_mem_leadingTerms (h5 : 5 ≤ p) {v : l ⊕ l → ZMod p}
    (hv : transvection v 1 ∈ H.map (reduce p l)) (k : ℕ) : rankOne v v ∈ leadingTerms H k := by
  obtain ⟨A, hA, hv⟩ := hv
  have hX : reduce p l (A - 1) = rankOne v v := by simp [hv, transvection_eq]
  obtain ⟨M, hM⟩ := exists_eq_nsmul (X := (A - 1) ^ 2) <| ext_iff_mulVec.2 fun x => by
    rw [map_pow, hX, sq, ← mulVec_mulVec]
    simp [rankOne_mulVec, form_smul_right, form_self]
  obtain ⟨Y, hY⟩ := exists_one_add_pow_prime_pow h5 hM (k + 1)
  rw [add_sub_cancel] at hY
  exact ⟨A - 1 + p • Y, hY ▸ pow_mem hA _, by rw [map_add, reduce_nsmul, add_zero, hX]⟩

theorem exists_mul_eq_one_add (h5 : 5 ≤ p) (hle : H ≤ symplecticGroup l ℤ_[p])
    (hH : symplecticGroup l (ZMod p) ≤ H.map (reduce p l)) (A : symplecticGroup l ℤ_[p]) (k : ℕ) :
    ∃ B ∈ H, ∃ X, A.1 * B = 1 + p ^ (k + 1) • X := by
  induction k with
  | zero =>
    obtain ⟨B, hB, (h : reduce p l B = reduce p l A⁻¹.1)⟩ :=
      hH (SymplecticGroup.map_mem A⁻¹.2 PadicInt.toZMod)
    obtain ⟨X, hX⟩ := exists_eq_nsmul (X := A.1 * B - 1) <| by
      rw [map_sub, map_mul, h, ← map_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, sub_self]
    exact ⟨B, hB, X, by rw [zero_add, pow_one, ← hX, add_sub_cancel]⟩
  | succ k ih =>
    obtain ⟨B, hB, X, hX⟩ := ih
    obtain ⟨Y, hY, hXY⟩ := neg_mem <| mem_of_rankOne_mem (natCast_ne_zero_of_lt two_pos (by omega : 2 < p))
      (fun v => rankOne_mem_leadingTerms h5 (hH (transvection_mem v 1)) k)
      (reduce_mul_J_add (hX ▸ mul_mem A.2 (hle hB)))
    obtain ⟨Z, hZ⟩ := exists_eq_nsmul (X := X + Y) (by simp [hXY])
    refine ⟨_, mul_mem hB hY, Z + p ^ k • (X * Y), ?_⟩
    rw [← mul_assoc, hX]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) p ^ (k + 1) • hZ

theorem symplecticGroup_le_of_le_map (h5 : 5 ≤ p) (hle : H ≤ symplecticGroup l ℤ_[p])
    (hclosed : IsClosed (H : Set (Matrix (l ⊕ l) (l ⊕ l) ℤ_[p])))
    (hH : symplecticGroup l (ZMod p) ≤ H.map (reduce p l)) : symplecticGroup l ℤ_[p] ≤ H := by
  intro A hA
  lift A to symplecticGroup l ℤ_[p] using hA
  choose B hB X hX using exists_mul_eq_one_add h5 hle hH A⁻¹
  have hzero : Tendsto (fun k => p ^ (k + 1) • X k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).comp (tendsto_add_atTop_nat 1)
    refine (h.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, fun k => (X k i j).norm_le_one⟩)).congr
      fun k => ?_
    rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow, Function.comp_apply]
  refine hclosed.mem_of_tendsto (b := atTop) ?_ (.of_forall hB)
  simpa only [← hX, ← mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mul, add_zero,
    mul_one] using (hzero.const_add 1).const_mul A.1

end MainClauses.AnabelianReciprocity.Tower.Example
