import Mathlib
open Filter Topology IsUltrametricDist
noncomputable section
namespace ArtinSoluble.L
variable (p : ℕ) [hp : Fact p.Prime] {A C α : Type} [NormedCommRing A] [NormedField C] {r ε : ℝ}

variable (A) in
class IndComplete [NormedAlgebra ℚ_[p] A] : Prop where
  out : ∀ x : A, ∃ S : Subalgebra ℚ_[p] A, x ∈ S ∧ IsComplete (S : Set A)
instance IndComplete.of_complete [NormedAlgebra ℚ_[p] A] [CompleteSpace A] : IndComplete p A := ⟨fun _ => ⟨⊤, trivial, isClosed_univ.isComplete⟩⟩
instance (priority := 90) IndComplete.of_integral [NormedAlgebra ℚ_[p] A] [Algebra.IsIntegral ℚ_[p] A] : IndComplete p A := ⟨fun x =>
  have : FiniteDimensional ℚ_[p] (Algebra.adjoin ℚ_[p] {x}).toSubmodule :=
    Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral x).fg_adjoin_singleton
  ⟨_, Algebra.self_mem_adjoin_singleton _ x, (Algebra.adjoin ℚ_[p] {x}).toSubmodule.complete_of_finiteDimensional⟩⟩

namespace Pow
theorem inv_p_pos : 0 < (p : ℝ)⁻¹ := by simp [hp.out.pos]
theorem inv_p_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
variable (C) in
theorem norm_p [NormedAlgebra ℚ_[p] C] : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Padic.norm_p]
theorem norm_nsmul [NormedAlgebra ℚ_[p] A] (n : ℕ) (x : A) : ‖n • x‖ = ‖(n : ℚ_[p])‖ * ‖x‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul]
theorem sq_lt (h0 : 0 < r) (h : r < (p : ℝ)⁻¹) : p * r ^ 2 < r := by
  rw [← lt_inv_mul_iff₀ (mod_cast hp.out.pos), sq]; gcongr
variable [IsUltrametricDist A] [IsUltrametricDist C] {x y : A}
theorem add_le {z : A} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r := e ▸ (norm_add_le_max x y).trans (max_le h k)
theorem sub_le {z : A} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) (e : z = x - y) : ‖z‖ ≤ r := add_le h ((norm_neg y).trans_le k) (by rw [e]; ring)
theorem unit_mul_le (h : ‖x - 1‖ ≤ 1) (k : ‖y‖ ≤ r) : ‖x * y‖ ≤ r :=   add_le ((norm_mul_le_of_le h k).trans_eq (one_mul r)) k (by ring)
theorem mul_sub_one_le (hr : r ≤ 1) (h : ‖x - 1‖ ≤ r) (k : ‖y - 1‖ ≤ r) : ‖x * y - 1‖ ≤ r :=   add_le h (unit_mul_le (h.trans hr) k) (by ring)
theorem pow_sub_one_le (hr : r ≤ 1) (h : ‖x - 1‖ ≤ r) (n : ℕ) : ‖x ^ n - 1‖ ≤ r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans h
  | succ n ih => rw [pow_succ]; exact mul_sub_one_le hr ih h
theorem pow_sub_linear (h : ‖x - 1‖ ≤ 1) (n : ℕ) : ‖x ^ n - 1 - n • (x - 1)‖ ≤ ‖x - 1‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact add_le ih ((norm_mul_le_of_le (pow_sub_one_le h le_rfl n) le_rfl).trans_eq (sq _).symm) (by rw [succ_nsmul]; ring)
theorem norm_of_sub_one {x : C} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)
theorem inv_sub_one {x : C} (h : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ = ‖x - 1‖ := by
  rw [← one_div, div_sub_one (by rintro rfl; simp at h), norm_div, norm_of_sub_one h, div_one, norm_sub_rev]

variable (C) in
def nearOne (h0 : 0 ≤ r) (h1 : r < 1) : Subgroup Cˣ where
  carrier := {u | ‖(u : C) - 1‖ ≤ r}
  one_mem' := by simpa
  mul_mem' := mul_sub_one_le h1.le
  inv_mem' {u} h := by simpa [inv_sub_one (lt_of_le_of_lt h h1)] using h
@[simp] theorem mem_nearOne {h0 : 0 ≤ r} {h1 : r < 1} {u : Cˣ} : u ∈ nearOne C h0 h1 ↔ ‖(u : C) - 1‖ ≤ r := by rfl
theorem isClosed_nearOne (h0 : 0 ≤ r) (h1 : r < 1) : IsClosed (nearOne C h0 h1 : Set Cˣ) :=   isClosed_le (Units.continuous_val.sub continuous_const).norm continuous_const

variable [NormedAlgebra ℚ_[p] A] [NormedAlgebra ℚ_[p] C]
theorem pow_p_pow_le (h0 : (p : ℝ)⁻¹ ≤ r) (h1 : r ≤ 1) (h : ‖x - 1‖ ≤ r) (k : ℕ) : ‖x ^ p ^ k - 1‖ ≤ r ^ k * ‖x - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := pow_sub_one_le h1 h (p ^ k)
    have := (norm_nonneg _).trans h
    rw [pow_succ, pow_mul, pow_succ' r, mul_assoc]
    refine add_le ((pow_sub_linear (a.trans h1) p).trans ?_) ?_ (sub_add_cancel _ _).symm
    · rw [sq]; gcongr
    · rw [norm_nsmul p, Padic.norm_p]; gcongr
variable (A) in
theorem eventually_pow (hr : r < 1) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ x : A, ‖x - 1‖ ≤ r → ‖x ^ p ^ k - 1‖ ≤ ε := by
  have h1 := max_lt hr (inv_p_lt p)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).eventually_le_const hε] with k hk x hx
  exact (pow_p_pow_le p (le_max_right ..) h1.le (le_max_of_le_left hx) k).trans
    ((mul_le_of_le_one_right (by positivity) (hx.trans hr.le)).trans hk)
theorem pow_estimates (n : ℕ) (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖x ^ n - 1‖ ≤ ‖(n : ℚ_[p])‖ * ‖x - 1‖ ∧ ‖x ^ n - 1 - n • (x - 1)‖ ≤ ‖(n : ℚ_[p])‖ * (p * ‖x - 1‖ ^ 2) := by
  have key {x : A} {n : ℕ} (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (k : ‖x ^ n - 1 - n • (x - 1)‖ ≤ ‖(n : ℚ_[p])‖ * (p * ‖x - 1‖ ^ 2)) :
      ‖x ^ n - 1‖ ≤ ‖(n : ℚ_[p])‖ * ‖x - 1‖ := by
    refine add_le (k.trans ?_) (norm_nsmul p _ _).le (sub_add_cancel _ _).symm
    gcongr
    rw [← le_inv_mul_iff₀ (mod_cast hp.out.pos), sq]; gcongr
  refine (and_iff_right_of_imp (key h)).2 ?_
  induction n using Nat.recOnMul generalizing x with
  | zero => simp
  | one => simp; positivity
  | prime l hl =>
    rw [← mul_assoc]
    refine (pow_sub_linear (h.trans (inv_p_lt p).le) l).trans (le_mul_of_one_le_left (by positivity) ?_)
    obtain rfl | e := eq_or_ne p l
    · simp [hl.ne_zero]
    · simpa [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hl).2 e)] using hp.out.one_le
  | mul a b ha hb =>
    have h1 := pow_sub_one_le (h.trans (inv_p_lt p).le) le_rfl a
    have h2 := mul_le_mul h1 (key h (ha h)) (norm_nonneg _) (norm_nonneg _)
    rw [Nat.cast_mul, norm_mul]
    refine add_le (y := b • (x ^ a - 1 - a • (x - 1))) ((hb (h1.trans h)).trans ?_) ?_ (by simp only [nsmul_eq_mul]; push_cast; ring)
    · grw [sq, h2]; exact le_of_eq (by ring)
    · grw [norm_nsmul p, ha h]; exact le_of_eq (by ring)
theorem eq_one_of_pow {n : ℕ} (hn : n ≠ 0) (h : ‖x - 1‖ < (p : ℝ)⁻¹) (e : x ^ n = 1) : x = 1 := by
  have := (pow_estimates p n h.le).2
  rw [e, sub_self, zero_sub, norm_neg, norm_nsmul p] at this
  by_contra ne
  exact (sq_lt p (norm_sub_pos_iff.2 ne) h).not_ge (le_of_mul_le_mul_left this (by simpa))
theorem frob {x : C} (h : ‖x - 1‖ ≤ 1) (k : ℕ) : ‖x ^ p ^ k - 1 - (x - 1) ^ p ^ k‖ ≤ (p : ℝ)⁻¹ := by
  let y : (NormedField.valuation (K := C)).integer := ⟨x - 1, h⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out y 1 k
  have e : (x - 1 + 1) ^ p ^ k = (x - 1) ^ p ^ k + 1 ^ p ^ k + p * (x - 1) * 1 * r := congrArg Subtype.val hr
  rw [sub_add_cancel, one_pow] at e
  rw [show x ^ p ^ k - 1 - (x - 1) ^ p ^ k = p * ((x - 1) * r) by linear_combination e, norm_mul, norm_p]
  exact mul_le_of_le_one_right (by positivity) (y * r).2
variable (C) in
theorem exists_of_pow (k : ℕ) (hr : r < 1) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ x : C, ‖x ^ p ^ k - 1‖ ≤ r → ‖x - 1‖ ≤ s := by
  have k0 := pow_pos hp.out.pos k
  have h0 : 0 < max r (p : ℝ)⁻¹ := lt_max_of_lt_right (inv_p_pos p)
  refine ⟨_, Real.rpow_pos_of_pos h0 ((p ^ k : ℕ) : ℝ)⁻¹, Real.rpow_lt_one h0.le (max_lt hr (inv_p_lt p)) (by positivity),
    fun x hx => le_of_pow_le_pow_left₀ k0.ne' (by positivity) ?_⟩
  have h1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) k0.ne').1 (by rw [← norm_pow, norm_of_sub_one (hx.trans_lt hr)])
  rw [Real.rpow_inv_natCast_pow h0.le k0.ne', ← norm_pow]
  exact sub_le (le_max_of_le_left hx) (le_max_of_le_right (frob p (sub_le h1.le norm_one.le rfl) k)) (by ring)
theorem lt_of_pow {x : C} {k : ℕ} (h : ‖x ^ p ^ k - 1‖ < 1) : ‖x - 1‖ < 1 :=   let ⟨_, _, a, b⟩ := exists_of_pow p C k h; (b x le_rfl).trans_lt a
theorem exists_addChar [IndComplete p A] (h : ‖x - 1‖ < 1) : ∃ κ : AddChar ℤ_[p] A, Continuous κ ∧ κ 1 = x := by
  obtain ⟨S, hx, hS⟩ := IndComplete.out (p := p) (x - 1)
  have : CompleteSpace S := hS.completeSpace_coe
  let _ := ((algebraMap ℚ_[p] S).comp PadicInt.Coe.ringHom).toAlgebra
  have : IsBoundedSMul ℤ_[p] S := .of_norm_smul_le fun r y => by
    change ‖algebraMap ℚ_[p] A r * y‖ ≤ _; rw [← Algebra.smul_def]; exact norm_smul_le (r : ℚ_[p]) (y : A)
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (⟨_, hx⟩ : S)) h
  exact ⟨S.val.toMonoidHom.compAddChar (PadicInt.addChar_of_value_at_one _ t),
    continuous_subtype_val.comp (PadicInt.continuous_addChar_of_value_at_one t), by simp⟩
end Pow
end ArtinSoluble.L
