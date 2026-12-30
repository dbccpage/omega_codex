import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
import Mathlib.Algebra.Lie.CartanCriterion
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.SquareZeroPerturbation
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Burnside
section

open Polynomial

noncomputable section
namespace AutomorphyLifting.Q.TruncatedExpLog

variable (K : Type) [Field K]

def logPoly (m : ℕ) : K[X] :=
  ∑ j ∈ Finset.range m, C ((-1 : K) ^ j / ((j : K) + 1)) * X ^ (j + 1)

def expPoly (m : ℕ) (L : K[X]) : K[X] :=
  ∑ k ∈ Finset.range m, C ((k.factorial : K)⁻¹) * L ^ k

theorem X_dvd_logPoly (m : ℕ) : (X : K[X]) ∣ logPoly K m :=
  Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (dvd_pow_self X (Nat.succ_ne_zero j)) _

variable [CharZero K]

theorem derivative_logPoly (m : ℕ) :
    derivative (logPoly K m) = ∑ j ∈ Finset.range m, (-X : K[X]) ^ j := by
  unfold logPoly
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [derivative_C_mul_X_pow]
  have : (-1 : K) ^ j / ((j : K) + 1) * ((j + 1 : ℕ) : K) = (-1) ^ j := by
    push_cast; field_simp
  rw [this, Nat.add_sub_cancel, neg_pow (X : K[X]) j]; simp

theorem mul_derivative_logPoly (m : ℕ) :
    (1 + X) * derivative (logPoly K m) = 1 - (-X : K[X]) ^ m := by
  rw [derivative_logPoly, ← mul_neg_geom_sum, sub_neg_eq_add]

theorem derivative_expPoly (n : ℕ) (L : K[X]) :
    derivative (expPoly K (n + 1) L) = expPoly K n L * derivative L := by
  unfold expPoly
  rw [derivative_sum, Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_zero, mul_one, derivative_C, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul, derivative_pow, Nat.add_sub_cancel]
  have hk : ((k + 1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk' : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((k + 1).factorial : K)⁻¹ * ((k + 1 : ℕ) : K) = (k.factorial : K)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast
    have h1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
  rw [← this, C_mul]
  simp only [map_natCast]
  ring

theorem one_add_X_mul_derivative_expPoly_logPoly (n : ℕ) : ∃ W : K[X],
    (1 + X) * derivative (expPoly K (n + 1) (logPoly K (n + 1))) =
      expPoly K (n + 1) (logPoly K (n + 1)) + X ^ n * W := by
  obtain ⟨L1, hL1⟩ := X_dvd_logPoly K (n + 1)
  have hs : expPoly K (n + 1) (logPoly K (n + 1)) = expPoly K n (logPoly K (n + 1)) +
      C ((n.factorial : K)⁻¹) * (logPoly K (n + 1)) ^ n := by
    unfold expPoly; rw [Finset.sum_range_succ]
  refine ⟨-(C ((n.factorial : K)⁻¹) * L1 ^ n) -
    expPoly K n (logPoly K (n + 1)) * ((-1) ^ (n + 1) * X), ?_⟩
  rw [derivative_expPoly, mul_left_comm, mul_derivative_logPoly, hs, hL1, neg_pow (X : K[X]) (n + 1)]
  ring

omit [CharZero K] in
theorem coeff_zero_expPoly (n : ℕ) : (expPoly K (n + 1) (logPoly K (n + 1))).coeff 0 = 1 := by
  have h0 : eval 0 (logPoly K (n + 1)) = 0 := by
    obtain ⟨L1, hL1⟩ := X_dvd_logPoly K (n + 1)
    rw [hL1]; simp
  rw [coeff_zero_eq_eval_zero]
  unfold expPoly
  rw [eval_finsetSum, Finset.sum_range_succ']
  simp [h0]

theorem dvd_expPoly_logPoly (m : ℕ) :
    (X : K[X]) ^ m ∣ expPoly K m (logPoly K m) - (1 + X) := by
  rcases m with _ | n
  · simp
  obtain ⟨W, hW⟩ := one_add_X_mul_derivative_expPoly_logPoly K n
  set F := expPoly K (n + 1) (logPoly K (n + 1)) with hF
  have hc0 : F.coeff 0 = 1 := coeff_zero_expPoly K n
  have hrec : ∀ i, i < n → ((i : K) + 1) * F.coeff (i + 1) + (i : K) * F.coeff i = F.coeff i := by
    intro i hi
    have h := congrArg (fun p => p.coeff i) hW
    simp only [coeff_add] at h
    have hz : (X ^ n * W : K[X]).coeff i = 0 := by
      rw [coeff_X_pow_mul']; simp [Nat.not_le.mpr hi]
    rw [hz, add_zero, add_mul, one_mul, coeff_add] at h
    rcases i with _ | i
    · simpa [coeff_derivative, mul_coeff_zero] using h
    · rw [coeff_X_mul, coeff_derivative, coeff_derivative] at h
      push_cast at h ⊢
      linear_combination h
  have hc1 : 0 < n → F.coeff 1 = 1 := by
    intro hn
    have := hrec 0 hn
    simpa [hc0] using this
  have hz : ∀ i, i + 2 ≤ n → F.coeff (i + 2) = 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h := hrec 1 (by omega)
      have h1 : ((1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 1
      have : (((1 : ℕ) : K) + 1) * F.coeff 2 = 0 := by
        have h' := h
        simp only [Nat.cast_one, one_mul] at h' ⊢
        linear_combination h'
      exact (mul_eq_zero.mp this).resolve_left h1
    | succ i ih =>
      intro hi
      have h := hrec (i + 2) (by omega)
      rw [ih (by omega), mul_zero, add_zero] at h
      have h1 : (((i + 2 : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (i + 2)
      exact (mul_eq_zero.mp h).resolve_left h1
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_add, coeff_one, coeff_X]
  rcases d with _ | _ | d
  · simp [hc0]
  · simp [hc1 (by omega)]
  · have := hz d (by omega)
    simp [this]

end AutomorphyLifting.Q.TruncatedExpLog
end
end
section

open scoped Matrix
open Polynomial

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.TruncatedExpLog

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {K : Type} [Field K]

theorem pow_card_zero {x : Matrix ι ι K} (hx : IsNilpotent x) : x ^ Fintype.card ι = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx
  have h2 : x.charpoly = X ^ Fintype.card ι := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly x
  rwa [h2, map_pow, aeval_X] at h3

theorem aeval_logPoly (N : Matrix ι ι K) (m : ℕ) : aeval N (logPoly K m) =
    ∑ j ∈ Finset.range m, ((-1 : K) ^ j / ((j : K) + 1)) • N ^ (j + 1) := by
  unfold logPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem aeval_expPoly (N : Matrix ι ι K) (m : ℕ) (L : K[X]) : aeval N (expPoly K m L) =
    ∑ k ∈ Finset.range m, ((k.factorial : K)⁻¹) • (aeval N L) ^ k := by
  unfold expPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, Algebra.smul_def]

theorem truncated_log_eq_aeval_logPoly (u : Matrix ι ι K) : unipotentLog₃ u = aeval (u - 1) (logPoly K (Fintype.card ι)) :=
  (aeval_logPoly _ _).symm

theorem truncated_exp_aeval (N : Matrix ι ι K) (L : K[X]) :
    expN (aeval N L) = aeval N (expPoly K (Fintype.card ι) L) :=
  (aeval_expPoly _ _ _).symm

theorem truncated_log_pow_card_eq_zero {u : Matrix ι ι K} (hu : Unip u) : unipotentLog₃ u ^ Fintype.card ι = 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (X_dvd_logPoly K (Fintype.card ι)) (Fintype.card ι)
  rw [truncated_log_eq_aeval_logPoly, ← map_pow, hq, map_mul, map_pow, aeval_X, pow_card_zero hu, zero_mul]

theorem isNilpotent_truncated_log {u : Matrix ι ι K} (hu : Unip u) : IsNilpotent (unipotentLog₃ u) := ⟨_, truncated_log_pow_card_eq_zero hu⟩

variable [CharZero K]

theorem truncated_exp_truncated_log {u : Matrix ι ι K} (hu : Unip u) : expN (unipotentLog₃ u) = u := by
  obtain ⟨q, hq⟩ := dvd_expPoly_logPoly K (Fintype.card ι)
  have h : aeval (u - 1) (expPoly K (Fintype.card ι) (logPoly K (Fintype.card ι)) - (1 + X)) = 0 := by
    rw [hq, map_mul, map_pow, aeval_X, pow_card_zero hu, zero_mul]
  rw [map_sub, map_add, map_one, aeval_X, sub_eq_zero] at h
  rw [truncated_log_eq_aeval_logPoly, truncated_exp_aeval, h]
  abel

theorem rat_smul (q : ℚ) (y : Matrix ι ι K) : q • y = (q : K) • y := by
  ext i j
  simp [Matrix.smul_apply, Rat.smul_def]

theorem nilpotent_exp_eq_sum_range {x : Matrix ι ι K} {M : ℕ} (h : x ^ M = 0) :
    IsNilpotent.exp x = ∑ i ∈ Finset.range M, ((i.factorial : K)⁻¹) • x ^ i := by
  rw [IsNilpotent.exp_eq_sum h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rat_smul]
  push_cast
  rfl

theorem truncated_exp_eq_exp {x : Matrix ι ι K} (hx : IsNilpotent x) : expN x = IsNilpotent.exp x :=
  (nilpotent_exp_eq_sum_range (pow_card_zero hx)).symm

theorem truncated_exp_add {x y : Matrix ι ι K} (hc : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    expN (x + y) = expN x * expN y := by
  rw [truncated_exp_eq_exp (hc.isNilpotent_add hx hy), truncated_exp_eq_exp hx, truncated_exp_eq_exp hy,
    IsNilpotent.exp_add_of_commute hc hx hy]

theorem truncated_exp_zero : expN (0 : Matrix ι ι K) = 1 := by
  rw [truncated_exp_eq_exp IsNilpotent.zero, IsNilpotent.exp_zero]

theorem truncated_exp_mul_neg {x : Matrix ι ι K} (hx : IsNilpotent x) : expN x * expN (-x) = 1 := by
  rw [truncated_exp_eq_exp hx, truncated_exp_eq_exp hx.neg, IsNilpotent.exp_mul_exp_neg_self hx]

theorem truncated_exp_nsmul {x : Matrix ι ι K} (hx : IsNilpotent x) (t : ℕ) :
    expN ((t : K) • x) = expN x ^ t := by
  induction t with
  | zero => simp [truncated_exp_zero]
  | succ t ih =>
    have hc : Commute ((t : K) • x) x := (Commute.refl x).smul_left _
    have e : ((t + 1 : ℕ) : K) • x = (t : K) • x + x := by push_cast; rw [add_smul, one_smul]
    rw [e, truncated_exp_add hc (hx.smul _) hx, ih, pow_succ]

theorem unipotent_truncated_exp {x : Matrix ι ι K} (hx : IsNilpotent x) : Unip (expN x) := by
  unfold Unip
  rw [truncated_exp_eq_exp hx]
  exact IsNilpotent.isNilpotent_exp_sub_one hx

theorem eq_zero_of_expN {z : Matrix ι ι K} (hz : IsNilpotent z) (h1 : expN z = 1) : z = 0 := by
  have key : ∀ k, z ^ (k + 1) = 0 → z = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      have h3 : z ^ (k + 3) = 0 := by rw [pow_succ, hk, zero_mul]
      have e := nilpotent_exp_eq_sum_range h3
      rw [← truncated_exp_eq_exp hz, h1, Finset.sum_range_succ', Finset.sum_range_succ'] at e
      have e2 := congrArg (fun w => z ^ k * w) e
      simp only [mul_add, Finset.mul_sum, Matrix.mul_smul] at e2
      have hs : ∀ i, z ^ k * z ^ (i + 1 + 1) = 0 := by
        intro i
        rw [← pow_add, show k + (i + 1 + 1) = (k + 2) + i by omega, pow_add, hk, zero_mul]
      simp only [hs, smul_zero, Finset.sum_const_zero, zero_add] at e2
      simpa [pow_succ] using e2.symm
  obtain ⟨m, hm⟩ := hz
  exact key m (by rw [pow_succ, hm, zero_mul])

theorem commute_truncated_exp (x : Matrix ι ι K) : Commute x (expN x) :=
  Commute.sum_right _ _ _ fun _ _ => ((Commute.refl x).pow_right _).smul_right _

theorem commute_truncated_log {x u : Matrix ι ι K} (h : Commute x u) : Commute x (unipotentLog₃ u) :=
  Commute.sum_right _ _ _ fun _ _ =>
    ((h.sub_right (Commute.one_right x)).pow_right _).smul_right _

theorem truncated_log_truncated_exp {x : Matrix ι ι K} (hx : IsNilpotent x) : unipotentLog₃ (expN x) = x := by
  have hu := unipotent_truncated_exp hx
  have hy := isNilpotent_truncated_log hu
  have hc : Commute x (unipotentLog₃ (expN x)) := commute_truncated_log (commute_truncated_exp x)
  have hz : expN (unipotentLog₃ (expN x) + (-x)) = 1 := by
    rw [truncated_exp_add hc.symm.neg_right hy hx.neg, truncated_exp_truncated_log hu, truncated_exp_mul_neg hx]
  have := eq_zero_of_expN (hc.symm.neg_right.isNilpotent_add hy hx.neg) hz
  exact (add_neg_eq_zero.mp this)

omit [CharZero K] in
theorem truncated_log_conj (u : Matrix ι ι K) (g : GL ι K) :
    unipotentLog₃ (g.val * u * g⁻¹.val) = g.val * unipotentLog₃ u * g⁻¹.val := by
  have e : g.val * u * g⁻¹.val - 1 = g.val * (u - 1) * g⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  unfold unipotentLog₃
  rw [e, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Units.conj_pow, Matrix.mul_smul, Matrix.smul_mul]

omit [CharZero K] in
theorem pow_block (A : Matrix ι ι K) (B : Matrix ι τ K) (D : Matrix τ τ K) (k : ℕ) :
    ∃ B', (Matrix.fromBlocks A B 0 D) ^ k = Matrix.fromBlocks (A ^ k) B' 0 (D ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | succ k ih =>
    obtain ⟨B', h⟩ := ih
    exact ⟨A ^ k * B + B' * D, by rw [pow_succ, h, Matrix.fromBlocks_multiply]; simp [pow_succ]⟩

omit [CharZero K] in
theorem pow_toBlocks {w : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hw : w.toBlocks₂₁ = 0) (k : ℕ) :
    (w ^ k).toBlocks₁₁ = w.toBlocks₁₁ ^ k := by
  obtain ⟨B', h⟩ := pow_block w.toBlocks₁₁ w.toBlocks₁₂ w.toBlocks₂₂ k
  have e : Matrix.fromBlocks w.toBlocks₁₁ w.toBlocks₁₂ 0 w.toBlocks₂₂ = w := by
    rw [← hw]; exact Matrix.fromBlocks_toBlocks w
  rw [e] at h
  rw [h, Matrix.toBlocks_fromBlocks₁₁]

omit [CharZero K] in
theorem sub_one_blocks {u : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hu : u.toBlocks₂₁ = 0) :
    (u - 1).toBlocks₂₁ = 0 ∧ (u - 1).toBlocks₁₁ = u.toBlocks₁₁ - 1 := by
  constructor
  · ext i j
    have := congrFun (congrFun hu i) j
    simpa [Matrix.toBlocks₂₁, Matrix.one_apply] using this
  · ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]

omit [CharZero K] in
theorem unip_block {u : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (h0 : u.toBlocks₂₁ = 0) (hu : Unip u) :
    Unip u.toBlocks₁₁ := by
  obtain ⟨h1, h2⟩ := sub_one_blocks h0
  obtain ⟨m, hm⟩ := hu
  refine ⟨m, ?_⟩
  rw [← h2, ← pow_toBlocks h1, hm]
  rfl

omit [CharZero K] in
theorem truncated_log_upper_left_block {u : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (h0 : u.toBlocks₂₁ = 0) (hu : Unip u) :
    unipotentLog₃ u.toBlocks₁₁ = (unipotentLog₃ u).toBlocks₁₁ := by
  obtain ⟨h1, h2⟩ := sub_one_blocks h0
  have hA := pow_card_zero (unip_block h0 hu)
  have e : (unipotentLog₃ u).toBlocks₁₁ = pLin (unipotentLog₃ u) := rfl
  rw [e]
  unfold unipotentLog₃
  rw [map_sum, Fintype.card_sum, Finset.sum_range_add]
  have hz : ∀ x, ((-1 : K) ^ (Fintype.card ι + x) / (((Fintype.card ι + x : ℕ) : K) + 1)) •
      (u.toBlocks₁₁ - 1) ^ (Fintype.card ι + x + 1) = 0 := by
    intro x
    rw [show Fintype.card ι + x + 1 = Fintype.card ι + (x + 1) by omega, pow_add (u.toBlocks₁₁ - 1), hA, zero_mul, smul_zero]
  have hp : ∀ j : ℕ, pLin (((-1 : K) ^ j / ((j : K) + 1)) • (u - 1) ^ (j + 1)) =
      ((-1 : K) ^ j / ((j : K) + 1)) • (u.toBlocks₁₁ - 1) ^ (j + 1) := by
    intro j
    rw [map_smul, ← h2, ← pow_toBlocks h1]
    rfl
  simp only [hp, hz, Finset.sum_const_zero, add_zero]

end AutomorphyLifting.Q.TruncatedExpLog

namespace AutomorphyLifting.Q

theorem propE1 : PropE1 := by
  intro ι τ K _ _ _ _ _ _
  refine ⟨fun u hu => ⟨TruncatedExpLog.isNilpotent_truncated_log hu, TruncatedExpLog.truncated_exp_truncated_log hu, fun t => ?_⟩,
    fun x hx => ⟨TruncatedExpLog.unipotent_truncated_exp hx, TruncatedExpLog.truncated_log_truncated_exp hx⟩, TruncatedExpLog.truncated_log_conj,
    fun u h0 hu => ⟨TruncatedExpLog.unip_block h0 hu, TruncatedExpLog.truncated_log_upper_left_block h0 hu⟩⟩
  rw [TruncatedExpLog.truncated_exp_nsmul (TruncatedExpLog.isNilpotent_truncated_log hu), TruncatedExpLog.truncated_exp_truncated_log hu]

end AutomorphyLifting.Q

end
end
section

open scoped Matrix

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.TruncatedExpLog

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem eval_eq_aeval {σ : Type} (f : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.eval f P = MvPolynomial.aeval f P :=
  (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval f) P).symm

theorem exists_rmul (m : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) :
    ∃ P' : MvPolynomial (ι × ι) K, ∀ a : Matrix ι ι K, evalAt a P' = evalAt (a * m) P := by
  refine ⟨MvPolynomial.aeval (fun ij : ι × ι => ∑ l, MvPolynomial.X (ij.1, l) *
    MvPolynomial.C (m l ij.2)) P, fun a => ?_⟩
  unfold evalAt
  rw [eval_eq_aeval, MvPolynomial.comp_aeval_apply, eval_eq_aeval]
  congr 2
  funext ij
  simp [Matrix.mul_apply]

theorem exists_curve (s x : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) :
    ∃ p : Polynomial K, ∀ t : K, p.eval t = evalAt (s * expN (t • x)) P := by
  let e : ι × ι → Polynomial K := fun ij => ∑ l, Polynomial.C (s ij.1 l) *
    ∑ k ∈ Finset.range (Fintype.card ι),
      Polynomial.C ((k.factorial : K)⁻¹ * (x ^ k) l ij.2) * Polynomial.X ^ k
  refine ⟨MvPolynomial.aeval e P, fun t => ?_⟩
  have h1 : Polynomial.eval t (MvPolynomial.aeval e P) =
      Polynomial.aeval t (MvPolynomial.aeval e P) := by
    rw [Polynomial.coe_aeval_eq_eval]
  rw [h1, MvPolynomial.comp_aeval_apply]
  unfold evalAt
  rw [eval_eq_aeval]
  congr 2
  funext ij
  simp only [e, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, expN,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_pow, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

def HasPrimeVanishingIdeal (S : Set (GL ι K)) : Prop :=
  ∀ P Q : MvPolynomial (ι × ι) K, (∀ s ∈ S, evalAt s.val P * evalAt s.val Q = 0) →
    (∀ s ∈ S, evalAt s.val P = 0) ∨ ∀ s ∈ S, evalAt s.val Q = 0

def mulPowers (S : Set (GL ι K)) (u : GL ι K) : Set (GL ι K) := {h | ∃ s ∈ S, ∃ t : ℕ, h = s * u ^ t}

variable [CharZero K]

theorem spread {S : Set (GL ι K)} {u : GL ι K} (hu : Unip u.val) {T : Set ℕ} (hT : T.Infinite)
    (R : MvPolynomial (ι × ι) K) (h : ∀ t ∈ T, ∀ s ∈ S, evalAt (s * u ^ t).val R = 0) :
    ∀ t : ℕ, ∀ s ∈ S, evalAt (s * u ^ t).val R = 0 := by
  intro t s hs
  obtain ⟨p, hp⟩ := exists_curve s.val (unipotentLog₃ u.val) R
  have hpt : ∀ t : ℕ, p.eval (t : K) = evalAt (s * u ^ t).val R := by
    intro t
    rw [hp, truncated_exp_nsmul (isNilpotent_truncated_log hu), truncated_exp_truncated_log hu]
    simp
  have hz : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ?_
    refine (hT.image Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hpt t).trans (h t ht s hs)
  rw [← hpt, hz]
  simp

theorem hasPrimeVanishingIdeal_mulPowers {S : Set (GL ι K)} (hS : HasPrimeVanishingIdeal S) {u : GL ι K} (hu : Unip u.val) :
    HasPrimeVanishingIdeal (mulPowers S u) := by
  intro P Q hPQ
  choose Pt hPt using fun t : ℕ => exists_rmul (u ^ t).val P
  choose Qt hQt using fun t : ℕ => exists_rmul (u ^ t).val Q
  let TP : Set ℕ := {t | ∀ s ∈ S, evalAt s.val (Pt t) = 0}
  let TQ : Set ℕ := {t | ∀ s ∈ S, evalAt s.val (Qt t) = 0}
  have hcov : TP ∪ TQ = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    refine hS (Pt t) (Qt t) fun s hs => ?_
    rw [hPt, hQt, ← Units.val_mul]
    exact hPQ _ ⟨s, hs, t, rfl⟩
  have hinf : (TP ∪ TQ).Infinite := by rw [hcov]; exact Set.infinite_univ
  rcases Set.infinite_union.mp hinf with hI | hI
  · left
    have := spread (S := S) hu hI P fun t ht s hs => by
      have := ht s hs
      rwa [hPt, ← Units.val_mul] at this
    rintro _ ⟨s, hs, t, rfl⟩
    exact this t s hs
  · right
    have := spread (S := S) hu hI Q fun t ht s hs => by
      have := ht s hs
      rwa [hQt, ← Units.val_mul] at this
    rintro _ ⟨s, hs, t, rfl⟩
    exact this t s hs

theorem unip_inv {u : GL ι K} (hu : Unip u.val) : Unip (u⁻¹).val := by
  have hn := isNilpotent_truncated_log hu
  have e : (u⁻¹).val = expN (-unipotentLog₃ u.val) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have := truncated_exp_mul_neg hn
    rwa [truncated_exp_truncated_log hu] at this
  rw [e]
  exact unipotent_truncated_exp hn.neg

theorem mul_mem_coset {g0 : GL ι K} {G : Set (GL ι K)} {c w : GL ι K} (hc : c ∈ cosetP g0 G)
    (hw : w ∈ unipotentGenerated G) : c * w ∈ cosetP g0 G := by
  obtain ⟨h, hh, rfl⟩ := hc
  exact ⟨h * w, mul_mem hh hw, (mul_assoc _ _ _).symm⟩

theorem exists_big {g0 : GL ι K} {G : Subgroup (GL ι K)} {w : GL ι K}
    (hw : w ∈ unipotentGenerated (G : Set (GL ι K))) : ∀ S : Set (GL ι K), HasPrimeVanishingIdeal S →
      S ⊆ cosetP g0 (G : Set (GL ι K)) →
      ∃ S' : Set (GL ι K), HasPrimeVanishingIdeal S' ∧ S' ⊆ cosetP g0 (G : Set (GL ι K)) ∧ S ⊆ S' ∧
        ∀ s ∈ S, s * w ∈ S' := by
  have hgen : ∀ u : GL ι K, u ∈ unipotentGenerated (G : Set (GL ι K)) → Unip u.val →
      ∀ S : Set (GL ι K), HasPrimeVanishingIdeal S → S ⊆ cosetP g0 (G : Set (GL ι K)) →
      ∃ S' : Set (GL ι K), HasPrimeVanishingIdeal S' ∧ S' ⊆ cosetP g0 (G : Set (GL ι K)) ∧ S ⊆ S' ∧
        ∀ s ∈ S, s * u ∈ S' := by
    intro u hG hu S hS hC
    refine ⟨mulPowers S u, hasPrimeVanishingIdeal_mulPowers hS hu, ?_, fun s hs => ⟨s, hs, 0, by simp⟩,
      fun s hs => ⟨s, hs, 1, by simp⟩⟩
    rintro _ ⟨s, hs, t, rfl⟩
    exact mul_mem_coset (hC hs) (pow_mem hG t)
  have hw' : w ∈ Submonoid.closure
      ({u | u ∈ (G : Set (GL ι K)) ∧ Unip u.val} ∪ {u | u ∈ (G : Set (GL ι K)) ∧ Unip u.val}⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid]
    exact hw
  induction hw' using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hgen x hw hx.2
    · have : Unip x.val := by
        have := unip_inv (u := x⁻¹) hx.2
        simpa using this
      exact hgen x hw this
  | one =>
    intro S hS hC
    exact ⟨S, hS, hC, subset_rfl, fun s hs => by simpa using hs⟩
  | mul a b ha hb iha ihb =>
    intro S hS hC
    have ha' : a ∈ unipotentGenerated (G : Set (GL ι K)) := by
      have := Subgroup.closure_toSubmonoid {u | u ∈ (G : Set (GL ι K)) ∧ Unip u.val}
      rw [← this] at ha
      exact ha
    have hb' : b ∈ unipotentGenerated (G : Set (GL ι K)) := by
      have := Subgroup.closure_toSubmonoid {u | u ∈ (G : Set (GL ι K)) ∧ Unip u.val}
      rw [← this] at hb
      exact hb
    obtain ⟨S1, h1, c1, s1, m1⟩ := iha ha' S hS hC
    obtain ⟨S2, h2, c2, s2, m2⟩ := ihb hb' S1 h1 c1
    refine ⟨S2, h2, c2, s1.trans s2, fun s hs => ?_⟩
    rw [← mul_assoc]
    exact m2 _ (m1 s hs)

theorem hasPrimeVanishingIdeal_singleton (g0 : GL ι K) : HasPrimeVanishingIdeal ({g0} : Set (GL ι K)) := by
  intro P Q h
  rcases mul_eq_zero.mp (h g0 rfl) with h0 | h0
  · left; rintro _ rfl; exact h0
  · right; rintro _ rfl; exact h0

end AutomorphyLifting.Q.TruncatedExpLog

namespace AutomorphyLifting.Q

theorem propE4_of (h1 : PropE1) : PropE4 := by
  intro ι K _ _ _ _ G g0
  have h1mem : g0 ∈ cosetP g0 (G : Set (GL ι K)) := ⟨1, one_mem _, mul_one _⟩
  refine ⟨⟨_, g0, h1mem, rfl⟩, fun P Q h => ?_⟩
  have hPQ : ∀ c ∈ cosetP g0 (G : Set (GL ι K)), evalAt c.val P * evalAt c.val Q = 0 := by
    intro c hc
    exact h _ ⟨c, hc, rfl⟩
  by_contra hne
  push Not at hne
  obtain ⟨⟨_, ⟨c1, ⟨w1, hw1, rfl⟩, rfl⟩, n1⟩, ⟨_, ⟨c2, ⟨w2, hw2, rfl⟩, rfl⟩, n2⟩⟩ := hne
  obtain ⟨S1, i1, b1, s1, m1⟩ := TruncatedExpLog.exists_big (g0 := g0) hw1 {g0} (TruncatedExpLog.hasPrimeVanishingIdeal_singleton g0)
    (Set.singleton_subset_iff.mpr h1mem)
  obtain ⟨S2, i2, b2, s2, m2⟩ := TruncatedExpLog.exists_big (g0 := g0) hw2 S1 i1 b1
  have a1 : g0 * w1 ∈ S2 := s2 (m1 g0 rfl)
  have a2 : g0 * w2 ∈ S2 := m2 g0 (s1 rfl)
  rcases i2 P Q (fun s hs => hPQ s (b2 hs)) with h0 | h0
  · exact n1 (h0 _ a1)
  · exact n2 (h0 _ a2)

end AutomorphyLifting.Q

end
end
section

open scoped Matrix

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.TruncatedExpLog

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem unip_conj {u : Matrix ι ι K} (hu : Unip u) (g : GL ι K) :
    Unip (g.val * u * g⁻¹.val) := by
  obtain ⟨m, hm⟩ := hu
  have e : g.val * u * g⁻¹.val - 1 = g.val * (u - 1) * g⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  refine ⟨m, ?_⟩
  rw [e, Units.conj_pow, hm, mul_zero, zero_mul]

theorem conj_mem {G : Set (GL ι K)} {g : GL ι K} (hN : NormalisesSet {g} G) {x : Matrix ι ι K}
    (hx : x ∈ noriLieAlgebra G) : g.val * x * g⁻¹.val ∈ noriLieAlgebra G := by
  refine Submodule.span_induction (p := fun x _ => g.val * x * g⁻¹.val ∈ noriLieAlgebra G)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, hU, rfl⟩
    rw [← truncated_log_conj]
    refine Submodule.subset_span ⟨g * u * g⁻¹, hN g rfl u hu, ?_, ?_⟩
    · simpa using unip_conj hU g
    · simp
  · simp
  · intro a b _ _ ha hb
    rw [mul_add, add_mul]
    exact add_mem ha hb
  · intro c a _ ha
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ c ha

theorem coeff_double (c : ℕ → ℕ → K) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 2),
      c i j * (if 1 = i + j then 1 else 0) = c 0 1 + c 1 0 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h2 : ∀ i, ∑ j ∈ Finset.range (m + 2), c (i + 1 + 1) j *
      (if 1 = i + 1 + 1 + j then (1 : K) else 0) = 0 := fun i =>
    Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
  have h1 : ∑ j ∈ Finset.range (m + 2), c (0 + 1) j *
      (if 1 = 0 + 1 + j then (1 : K) else 0) = c 1 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)
      (fun j _ hj => by rw [if_neg (by omega), mul_zero])]
    simp
  have h0 : ∑ j ∈ Finset.range (m + 2), c 0 j *
      (if 1 = 0 + j then (1 : K) else 0) = c 0 1 := by
    rw [Finset.sum_eq_single_of_mem 1 (by simp)
      (fun j _ hj => by rw [if_neg (by omega), mul_zero])]
    simp
  simp only [h2, Finset.sum_const_zero]
  rw [h1, h0]
  ring

variable [CharZero K]

theorem conj_expand {x : Matrix ι ι K} (hx : IsNilpotent x) (y : Matrix ι ι K) (t : K) :
    expN (t • x) * y * expN (-(t • x)) =
      ∑ i ∈ Finset.range (Fintype.card ι + 2), ∑ j ∈ Finset.range (Fintype.card ι + 2),
        ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ * (-1) ^ j * t ^ (i + j)) •
          (x ^ i * y * x ^ j) := by
  have h0 := pow_card_zero hx
  have h2 : x ^ (Fintype.card ι + 2) = 0 := by rw [pow_add, h0, zero_mul]
  have ha : (t • x) ^ (Fintype.card ι + 2) = 0 := by rw [smul_pow, h2, smul_zero]
  have hb : (-(t • x)) ^ (Fintype.card ι + 2) = 0 := by rw [neg_pow, ha, mul_zero]
  have hxt : IsNilpotent (t • x) := hx.smul t
  rw [truncated_exp_eq_exp hxt, truncated_exp_eq_exp hxt.neg, nilpotent_exp_eq_sum_range ha, nilpotent_exp_eq_sum_range hb, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (-(t • x)) ^ j = ((-1 : K) ^ j * t ^ j) • x ^ j := by
    rw [← neg_smul, smul_pow, neg_pow t]
  rw [e, smul_pow, pow_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

theorem bracket_mem {x y : Matrix ι ι K} (hx : IsNilpotent x) (L : Submodule K (Matrix ι ι K))
    (h : ∀ t : ℕ, expN ((t : K) • x) * y * expN (-((t : K) • x)) ∈ L) : x * y - y * x ∈ L := by
  by_contra hn
  obtain ⟨f, hf, hL⟩ := Submodule.exists_le_ker_of_notMem hn
  let c : ℕ → ℕ → K := fun i j => (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ * (-1) ^ j *
    f (x ^ i * y * x ^ j)
  let p : Polynomial K := ∑ i ∈ Finset.range (Fintype.card ι + 2),
    ∑ j ∈ Finset.range (Fintype.card ι + 2), Polynomial.C (c i j) * Polynomial.X ^ (i + j)
  have hroot : ∀ t : ℕ, p.eval (t : K) = 0 := by
    intro t
    have h1 : f (expN ((t : K) • x) * y * expN (-((t : K) • x))) = 0 := hL (h t)
    rw [conj_expand hx] at h1
    rw [← h1]
    simp only [p, c, map_sum, map_smul, smul_eq_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hz : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ?_
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨t, rfl⟩
    exact hroot t
  have hc : p.coeff 1 = c 0 1 + c 1 0 := by
    rw [← coeff_double c (Fintype.card ι)]
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [hz, Polynomial.coeff_zero] at hc
  apply hf
  simp only [c] at hc
  simp at hc
  rw [map_sub]
  linear_combination -hc

theorem lie_gens {G : Subgroup (GL ι K)} {u : GL ι K} (hu : u ∈ G) (hU : Unip u.val)
    {y : Matrix ι ι K} (hy : y ∈ noriLieAlgebra (G : Set (GL ι K))) :
    unipotentLog₃ u.val * y - y * unipotentLog₃ u.val ∈ noriLieAlgebra (G : Set (GL ι K)) := by
  have hn := isNilpotent_truncated_log hU
  refine bracket_mem hn _ fun t => ?_
  have hg : (u ^ t) ∈ G := pow_mem hu t
  have hN : NormalisesSet {u ^ t} (G : Set (GL ι K)) := by
    rintro _ rfl h hh
    exact mul_mem (mul_mem hg hh) (inv_mem hg)
  have e1 : expN ((t : K) • unipotentLog₃ u.val) = (u ^ t).val := by
    rw [truncated_exp_nsmul hn, truncated_exp_truncated_log hU]; simp
  have e2 : expN (-((t : K) • unipotentLog₃ u.val)) = ((u ^ t)⁻¹).val := by
    symm
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [← e1]
    exact truncated_exp_mul_neg (hn.smul _)
  rw [e1, e2]
  exact conj_mem hN hy

theorem lie_mem {G : Subgroup (GL ι K)} {x y : Matrix ι ι K}
    (hx : x ∈ noriLieAlgebra (G : Set (GL ι K))) (hy : y ∈ noriLieAlgebra (G : Set (GL ι K))) :
    x * y - y * x ∈ noriLieAlgebra (G : Set (GL ι K)) := by
  refine Submodule.span_induction
    (p := fun x _ => x * y - y * x ∈ noriLieAlgebra (G : Set (GL ι K))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, hU, rfl⟩
    exact lie_gens hu hU hy
  · simp
  · intro a b _ _ ha hb
    have : (a + b) * y - y * (a + b) = (a * y - y * a) + (b * y - y * b) := by
      rw [add_mul, mul_add]; abel
    rw [this]
    exact add_mem ha hb
  · intro c a _ ha
    have : (c • a) * y - y * (c • a) = c • (a * y - y * a) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [this]
    exact Submodule.smul_mem _ c ha

end AutomorphyLifting.Q.TruncatedExpLog

namespace AutomorphyLifting.Q

theorem propE2_of (h1 : PropE1) : PropE2 := by
  intro ι K _ _ _ _ G
  exact ⟨fun _ hx _ hy => TruncatedExpLog.lie_mem hx hy, fun _ hN _ hx => TruncatedExpLog.conj_mem hN hx⟩

end AutomorphyLifting.Q

end
end
section

end
section

open scoped Matrix

noncomputable section
namespace AutomorphyLifting.Q.CartanCriterionCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

open Polynomial in
theorem nilp_of_trace_pow [CharZero K] (A : Matrix ι ι K)
    (h : ∀ k : ℕ, 0 < k → (A ^ k).trace = 0) : IsNilpotent A := by
  classical
  have hX : ∀ e : K[X], (aeval A (X * e)).trace = 0 := by
    intro e
    induction e using Polynomial.induction_on' with
    | add p q hp hq => simp only [mul_add, map_add, Matrix.trace_add, hp, hq, add_zero]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have e1 : (X * (C a * X ^ n) : K[X]) = C a * X ^ (n + 1) := by ring
      rw [e1, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, Matrix.trace_smul, h _ (Nat.succ_pos n), smul_zero]
  have hm : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly hm 0
  set r := A.charpoly.rootMultiplicity 0
  have hnd' : ¬ (X : K[X]) ∣ q := by simpa using hnd
  have cop : IsCoprime ((X : K[X]) ^ (r + 1)) q :=
    IsCoprime.pow_left ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hnd')
  obtain ⟨u, v, huv⟩ := cop
  have hkill : aeval A ((X : K[X]) ^ (r + 1) * q) = 0 := by
    have e1 : ((X : K[X]) ^ (r + 1) * q) = X * A.charpoly := by
      rw [hq]; simp only [map_zero, sub_zero]; ring
    rw [e1, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  set E := aeval A (u * (X : K[X]) ^ (r + 1)) with hE
  have hidem : E * E = E := by
    have e1 : E - E * E = aeval A ((u * v) * ((X : K[X]) ^ (r + 1) * q)) := by
      have e2 : (u * v) * ((X : K[X]) ^ (r + 1) * q)
          = (u * X ^ (r + 1)) * (1 - u * X ^ (r + 1)) := by
        rw [← huv]; ring
      rw [e2, map_mul, map_sub, map_one, ← hE, mul_sub, mul_one]
    rw [map_mul, hkill, mul_zero] at e1
    exact (sub_eq_zero.1 e1).symm
  have htr : E.trace = 0 := by
    have e1 : (u * (X : K[X]) ^ (r + 1)) = X * (u * X ^ r) := by ring
    rw [hE, e1]; exact hX _
  have hE0 : E = 0 := by
    have hid : IsIdempotentElem (Matrix.toLinAlgEquiv' E) := by
      unfold IsIdempotentElem; rw [← map_mul, hidem]
    have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid (by
      show LinearMap.trace K _ (Matrix.toLin' E) = 0
      rw [Matrix.trace_toLin'_eq]; exact htr)
    simpa using h0
  refine ⟨r + 1, ?_⟩
  have e1 : (X : K[X]) ^ (r + 1) = X ^ (r + 1) * (u * X ^ (r + 1)) + v * (X ^ (r + 1) * q) := by
    linear_combination (-(X : K[X]) ^ (r + 1)) * huv
  have e2 := congrArg (aeval A) e1
  rw [map_add, map_mul, map_mul (aeval A) v, hkill, ← hE, hE0] at e2
  simpa using e2

theorem conj_inv_mem (L : Submodule K (Matrix ι ι K)) (g : GL ι K)
    (hg : ∀ x ∈ L, g.val * x * g⁻¹.val ∈ L) {x : Matrix ι ι K} (hx : x ∈ L) :
    g⁻¹.val * x * g.val ∈ L := by
  have h1 : g⁻¹.val * g.val = 1 := by rw [← Units.val_mul]; simp
  have h2 : g.val * g⁻¹.val = 1 := by rw [← Units.val_mul]; simp
  let f : Matrix ι ι K →ₗ[K] Matrix ι ι K := LinearMap.mulLeft K g.val ∘ₗ LinearMap.mulRight K g⁻¹.val
  have hf : ∀ y, f y = g.val * y * g⁻¹.val := fun y => by simp [f, mul_assoc]
  let f' : L →ₗ[K] L := f.restrict (fun y hy => by rw [hf]; exact hg y hy)
  have inj : Function.Injective f' := by
    intro a b hab
    have h3 : g.val * a.1 * g⁻¹.val = g.val * b.1 * g⁻¹.val := by
      have := congrArg Subtype.val hab
      simpa [f', hf] using this
    have h4 := congrArg (fun m => g⁻¹.val * m * g.val) h3
    simp only [mul_assoc, h1, mul_one] at h4
    simp only [← mul_assoc, h1, one_mul] at h4
    exact Subtype.ext h4
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨x, hx⟩
  have h3 : g.val * y.1 * g⁻¹.val = x := by
    have := congrArg Subtype.val hy
    simpa [f', hf] using this
  rw [← h3]
  have : g⁻¹.val * (g.val * y.1 * g⁻¹.val) * g.val = y.1 := by
    calc g⁻¹.val * (g.val * y.1 * g⁻¹.val) * g.val
        = (g⁻¹.val * g.val) * y.1 * (g⁻¹.val * g.val) := by simp only [mul_assoc]
      _ = y.1 := by rw [h1]; simp
  rw [this]; exact y.2

def lieOf (N : Submodule K (Matrix ι ι K)) (hLie : ∀ x ∈ N, ∀ y ∈ N, x * y - y * x ∈ N) :
    LieSubalgebra K (Matrix ι ι K) :=
  { N with lie_mem' := fun {x y} hx hy => (by rw [Ring.lie_def]; exact hLie x hx y hy) }

theorem mem_lieOf {N : Submodule K (Matrix ι ι K)} {hLie : ∀ x ∈ N, ∀ y ∈ N, x * y - y * x ∈ N}
    {x : Matrix ι ι K} : x ∈ lieOf N hLie ↔ x ∈ N := Iff.rfl

theorem toEnd_sub (A : LieSubalgebra K (Matrix ι ι K)) (x : A) :
    LieModule.toEnd K A (ι → K) x = Matrix.toLin' x.1 := by
  ext v i
  rfl

theorem nilp_toLin_iff (x : Matrix ι ι K) : IsNilpotent (Matrix.toLin' x) ↔ IsNilpotent x := by
  constructor
  · intro h
    have h2 : IsNilpotent (Matrix.toLinAlgEquiv' x) := h
    have := h2.map (Matrix.toLinAlgEquiv' (R := K) (n := ι)).symm
    rwa [AlgEquiv.symm_apply_apply] at this
  · intro h
    exact h.map (Matrix.toLinAlgEquiv' (R := K) (n := ι))

theorem star (N : Submodule K (Matrix ι ι K)) (G0 : Set (GL ι K))
    (hLie : ∀ x ∈ N, ∀ y ∈ N, x * y - y * x ∈ N) (hnil : ∀ x ∈ N, IsNilpotent x)
    (hG : ∀ g ∈ G0, ∀ x ∈ N, g.val * x * g⁻¹.val ∈ N) (hS : SpanAll G0) :
    ∀ x ∈ N, x = 0 := by
  intro x₀ hx₀
  rcases isEmpty_or_nonempty ι with he | hne
  · ext i; exact (he.false i).elim
  let A := lieOf N hLie
  have hnilA : LieModule.IsNilpotent A (ι → K) := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    intro x
    rw [toEnd_sub, nilp_toLin_iff]
    exact hnil x.1 x.2
  have hnt := LieModule.nontrivial_max_triv_of_isNilpotent K A (ι → K)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K A (ι → K))
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hv' : ∀ x ∈ N, x *ᵥ v = 0 := fun x hx => by
    have := (LieModule.mem_maxTrivSubmodule K A (ι → K) v).1 hv ⟨x, hx⟩
    exact this
  let W : Submodule K (ι → K) :=
    { carrier := {w | ∀ x ∈ N, x *ᵥ w = 0}
      add_mem' := fun {a b} ha hb x hx => by
        rw [Matrix.mulVec_add, ha x hx, hb x hx, add_zero]
      zero_mem' := fun x _ => Matrix.mulVec_zero x
      smul_mem' := fun c a ha x hx => by
        rw [Matrix.mulVec_smul, ha x hx, smul_zero] }
  have hW1 : ∀ g ∈ G0, ∀ w ∈ W, g.val *ᵥ w ∈ W := by
    intro g hg w hw x hx
    have hc := conj_inv_mem N g (hG g hg) hx
    have h1 : g.val * g⁻¹.val = 1 := by rw [← Units.val_mul]; simp
    have e : x * g.val = g.val * (g⁻¹.val * x * g.val) := by
      simp only [← mul_assoc, h1, one_mul]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, hw _ hc, Matrix.mulVec_zero]
  have hW2 : ∀ m : Matrix ι ι K, ∀ w ∈ W, m *ᵥ w ∈ W := by
    intro m
    have hm : m ∈ Submodule.span K ((fun g : GL ι K => g.val) '' G0) := by
      rw [hS]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => obtain ⟨g, hg, rfl⟩ := hm; exact hW1 g hg
    | zero => intro w _; rw [Matrix.zero_mulVec]; exact W.zero_mem
    | add a b _ _ ha hb =>
      intro w hw; rw [Matrix.add_mulVec]; exact W.add_mem (ha w hw) (hb w hw)
    | smul c a _ ha =>
      intro w hw; rw [Matrix.smul_mulVec]; exact W.smul_mem c (ha w hw)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0'
  have hvW : v ∈ W := hv'
  ext a j
  have h3 := hW2 (Matrix.single j i 1) v hvW x₀ hx₀
  have h4 := congrFun h3 a
  have h5 : (Matrix.single j i (1 : K)) *ᵥ v = Pi.single j (v i) := by
    ext b
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, ite_and, eq_comm]
  rw [h5, Matrix.mulVec_single] at h4
  have hi' : v i ≠ 0 := hi
  simpa [hi'] using h4

end AutomorphyLifting.Q.CartanCriterionCasimir
end
end
section

open scoped Matrix

noncomputable section
namespace AutomorphyLifting.Q.CartanCriterionCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def radT (L : Submodule K (Matrix ι ι K)) : Submodule K (Matrix ι ι K) where
  carrier := {x | x ∈ L ∧ ∀ y ∈ L, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => ⟨L.add_mem ha.1 hb.1, fun y hy => by
    rw [add_mul, Matrix.trace_add, ha.2 y hy, hb.2 y hy, add_zero]⟩
  zero_mem' := ⟨L.zero_mem, fun y _ => by simp⟩
  smul_mem' := fun c a ha => ⟨L.smul_mem c ha.1, fun y hy => by
    rw [smul_mul_assoc, Matrix.trace_smul, ha.2 y hy, smul_zero]⟩

theorem rad_lie (L : Submodule K (Matrix ι ι K)) (hLie : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    {x z : Matrix ι ι K} (hx : x ∈ L) (hz : z ∈ radT L) : x * z - z * x ∈ radT L := by
  refine ⟨hLie x hx z hz.1, fun y hy => ?_⟩
  have h1 := hz.2 _ (hLie y hy x hx)
  have e : ((x * z - z * x) * y).trace = (z * (y * x - x * y)).trace := by
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [Matrix.trace_mul_comm x (z * y), mul_assoc]
  rw [e, h1]

theorem rad_conj (L : Submodule K (Matrix ι ι K)) (g : GL ι K)
    (hg : ∀ x ∈ L, g.val * x * g⁻¹.val ∈ L) {z : Matrix ι ι K} (hz : z ∈ radT L) :
    g.val * z * g⁻¹.val ∈ radT L := by
  refine ⟨hg z hz.1, fun y hy => ?_⟩
  have h1 := hz.2 _ (conj_inv_mem L g hg hy)
  have e : (g.val * z * g⁻¹.val * y).trace = (z * (g⁻¹.val * y * g.val)).trace := by
    rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [e, h1]

theorem span_conj {S : Set (Matrix ι ι K)} {T : Submodule K (Matrix ι ι K)} (g : GL ι K)
    (h : ∀ s ∈ S, g.val * s * g⁻¹.val ∈ T) :
    ∀ x ∈ Submodule.span K S, g.val * x * g⁻¹.val ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact T.add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc]; exact T.smul_mem c ha

theorem conj_comm (g : GL ι K) (a b : Matrix ι ι K) :
    g.val * (a * b - b * a) * g⁻¹.val
      = (g.val * a * g⁻¹.val) * (g.val * b * g⁻¹.val)
        - (g.val * b * g⁻¹.val) * (g.val * a * g⁻¹.val) := by
  have h1 : g⁻¹.val * g.val = 1 := by rw [← Units.val_mul]; simp
  have e : ∀ u v : Matrix ι ι K,
      (g.val * u * g⁻¹.val) * (g.val * v * g⁻¹.val) = g.val * (u * v) * g⁻¹.val := by
    intro u v
    calc (g.val * u * g⁻¹.val) * (g.val * v * g⁻¹.val)
        = g.val * u * (g⁻¹.val * g.val) * v * g⁻¹.val := by simp only [mul_assoc]
      _ = g.val * (u * v) * g⁻¹.val := by rw [h1]; simp only [mul_assoc, mul_one]
  rw [e, e, mul_sub, sub_mul]

variable [CharZero K] (L : Submodule K (Matrix ι ι K)) (G0 : Set (GL ι K))

theorem rad_comm (hLie : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (hG : ∀ g ∈ G0, ∀ x ∈ L, g.val * x * g⁻¹.val ∈ L) (hS : SpanAll G0) :
    ∀ a ∈ radT L, ∀ b ∈ radT L, a * b = b * a := by
  have hrl : ∀ x ∈ radT L, ∀ y ∈ radT L, x * y - y * x ∈ radT L :=
    fun x hx y hy => rad_lie L hLie hx.1 hy
  let R := lieOf (radT L) hrl
  have hT : LieModule.traceForm K R (ι → K) = 0 := by
    ext x y
    rw [LieModule.traceForm_apply_apply, toEnd_sub, toEnd_sub, ← Matrix.toLin'_mul,
      Matrix.trace_toLin'_eq]
    exact x.2.2 _ y.2.1
  have hn := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hT
  let N : Submodule K (Matrix ι ι K) :=
    Submodule.span K {x | ∃ a ∈ radT L, ∃ b ∈ radT L, x = a * b - b * a}
  have hNr : N ≤ radT L := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact hrl a ha b hb
  have hder : ∀ x ∈ N, ∃ y : LieAlgebra.derivedSeries K R 1, ((y : R) : Matrix ι ι K) = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      refine ⟨⟨⁅(⟨a, ha⟩ : R), (⟨b, hb⟩ : R)⁆, ?_⟩, rfl⟩
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    | zero => exact ⟨0, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', rfl⟩
    | smul c a _ ha =>
      obtain ⟨a', rfl⟩ := ha
      exact ⟨c • a', rfl⟩
  have hnil : ∀ x ∈ N, IsNilpotent x := by
    intro x hx
    obtain ⟨y, rfl⟩ := hder x hx
    have h1 := LieModule.isNilpotent_toEnd_of_isNilpotent K (LieAlgebra.derivedSeries K R 1) (ι → K) y
    have e : LieModule.toEnd K (LieAlgebra.derivedSeries K R 1) (ι → K) y
        = Matrix.toLin' ((y : R) : Matrix ι ι K) := by
      ext v i
      rfl
    rw [e, nilp_toLin_iff] at h1
    exact h1
  have hz := star N G0
    (fun x hx y hy => Submodule.subset_span ⟨x, hNr hx, y, hNr hy, rfl⟩) hnil
    (fun g hg x hx => span_conj g (by
      rintro s ⟨a, ha, b, hb, rfl⟩
      rw [conj_comm]
      exact Submodule.subset_span ⟨_, rad_conj L g (hG g hg) ha, _, rad_conj L g (hG g hg) hb, rfl⟩) x hx) hS
  intro a ha b hb
  exact sub_eq_zero.1 (hz _ (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩))

theorem rad_central (hLie : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (hG : ∀ g ∈ G0, ∀ x ∈ L, g.val * x * g⁻¹.val ∈ L) (hS : SpanAll G0) :
    ∀ y ∈ L, ∀ z ∈ radT L, y * z = z * y := by
  have hcomm := rad_comm L G0 hLie hG hS
  let N : Submodule K (Matrix ι ι K) :=
    Submodule.span K {x | ∃ y ∈ L, ∃ z ∈ radT L, x = y * z - z * y}
  have hNr : N ≤ radT L := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact rad_lie L hLie ha hb
  have hb : ∀ b : Matrix ι ι K, (∀ z ∈ radT L, b * z = z * b) → ∀ a ∈ N, (b * a).trace = 0 := by
    intro b hbz a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have e : b * (z * y) = z * (b * y) := by rw [← mul_assoc, hbz z hz, mul_assoc]
      rw [mul_sub, Matrix.trace_sub, e, Matrix.trace_mul_comm z, mul_assoc, sub_self]
    | zero => simp
    | add a c _ _ ha hc => rw [mul_add, Matrix.trace_add, ha, hc, add_zero]
    | smul c a _ ha => rw [mul_smul_comm, Matrix.trace_smul, ha, smul_zero]
  have hnil : ∀ a ∈ N, IsNilpotent a := by
    intro a ha
    refine nilp_of_trace_pow a fun k hk => ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    refine hb _ (fun z hz => ?_) a ha
    exact (Commute.pow_left (show Commute a z from hcomm a (hNr ha) z hz) m).eq
  have hz := star N G0
    (fun x hx y hy => by rw [hcomm x (hNr hx) y (hNr hy), sub_self]; exact N.zero_mem) hnil
    (fun g hg x hx => span_conj g (by
      rintro s ⟨a, ha, b, hb, rfl⟩
      rw [conj_comm]
      exact Submodule.subset_span ⟨_, hG g hg a ha, _, rad_conj L g (hG g hg) hb, rfl⟩) x hx) hS
  intro y hy z hzr
  exact sub_eq_zero.1 (hz _ (Submodule.subset_span ⟨y, hy, z, hzr, rfl⟩))

theorem rad_zero (hLie : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (hsp : L ≤ Submodule.span K {x | x ∈ L ∧ IsNilpotent x})
    (hG : ∀ g ∈ G0, ∀ x ∈ L, g.val * x * g⁻¹.val ∈ L) (hS : SpanAll G0) :
    ∀ x ∈ L, (∀ y ∈ L, (x * y).trace = 0) → x = 0 := by
  have descentField1 := rad_central L G0 hLie hG hS
  have hnil : ∀ z ∈ radT L, IsNilpotent z := by
    intro z hz
    refine nilp_of_trace_pow z fun k hk => ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    have key : ∀ y ∈ Submodule.span K {x | x ∈ L ∧ IsNilpotent x}, (z ^ m * y).trace = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem n hn =>
        have hc : Commute (z ^ m) n := Commute.pow_left (descentField1 n hn.1 z hz).symm m
        exact (Matrix.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_left hn.2)).eq_zero
      | zero => simp
      | add a c _ _ ha hc => rw [mul_add, Matrix.trace_add, ha, hc, add_zero]
      | smul c a _ ha => rw [mul_smul_comm, Matrix.trace_smul, ha, smul_zero]
    exact key z (hsp hz.1)
  intro x hx h
  exact star (radT L) G0 (fun a ha b hb => rad_lie L hLie ha.1 hb) hnil
    (fun g hg a ha => rad_conj L g (hG g hg) ha) hS x ⟨hx, h⟩

end AutomorphyLifting.Q.CartanCriterionCasimir

namespace AutomorphyLifting.Q

theorem propR : PropR := by
  intro ι K _ _ _ _ _ L G0 hLie hsp hG hS
  exact CartanCriterionCasimir.rad_zero L G0 hLie hsp hG hS

end AutomorphyLifting.Q
end
end
section

open scoped Matrix

noncomputable section
namespace AutomorphyLifting.Q.CartanCriterionCasimir

variable {K : Type} [Field K]

theorem dual_pair {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hs : ∀ x y, B x y = B y x) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ e e' : Fin (Module.finrank K W) → W,
      (∀ i j, B (e i) (e' j) = if i = j then 1 else 0) ∧
      (∀ x, x = ∑ i, B x (e' i) • e i) ∧ ∀ y, y = ∑ i, B (e i) y • e' i := by
  have hB : B.Nondegenerate :=
    ⟨fun x h => hn x h, fun y h => hn y fun x => by rw [hs]; exact h x⟩
  let b := Module.finBasis K W
  let b' := LinearMap.BilinForm.dualBasis B hB b
  have hd : ∀ i j, B (b i) (b' j) = if i = j then 1 else 0 := by
    intro i j
    rw [hs]
    exact LinearMap.BilinForm.apply_dualBasis_left hB b j i
  refine ⟨b, b', hd, fun x => ?_, fun y => ?_⟩
  · have e1 : ∀ i, B x (b' i) = b.repr x i := by
      intro i
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hd, smul_eq_mul]
      simp
    simp only [e1]
    exact (b.sum_repr x).symm
  · have e1 : ∀ i, B (b i) y = b'.repr y i := by
      intro i
      rw [hs]
      exact (LinearMap.BilinForm.dualBasis_repr_apply hB b y i).symm
    simp only [e1]
    exact (b'.sum_repr y).symm

theorem casimir_sum_eq_of_dual_bases {W A : Type} [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A]
    (B : LinearMap.BilinForm K W) {n : ℕ} (e e' f f' : Fin n → W)
    (hx : ∀ x, x = ∑ i, B x (e' i) • e i) (hy : ∀ y, y = ∑ i, B (e i) y • e' i)
    (hf : ∀ i j, B (f i) (f' j) = if i = j then 1 else 0) (μ : W →ₗ[K] W →ₗ[K] A) :
    ∑ i, μ (f i) (f' i) = ∑ i, μ (e i) (e' i) := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => B (f i) (e' j)
  let M' : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => B (e k) (f' i)
  have hMM : M * M'.transpose = 1 := by
    ext i l
    have e1 : (M * M'.transpose) i l = B (f i) (f' l) := by
      conv_rhs => rw [hy (f' l)]
      simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, M, M', Matrix.of_apply,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e1, hf, Matrix.one_apply]
  have hMM' : M'.transpose * M = 1 := mul_eq_one_comm.1 hMM
  have hs : ∀ k j, ∑ i, M i j * M' i k = if k = j then 1 else 0 := by
    intro k j
    have := congrFun (congrFun hMM' k) j
    rw [Matrix.one_apply, Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc ∑ i, μ (f i) (f' i)
      = ∑ i, ∑ j, ∑ k, (M i j * M' i k) • μ (e j) (e' k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hx (f i), hy (f' i)]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        show _ = (B (f i) (e' j) * B (e k) (f' i)) • _
        rw [mul_comm]
    _ = ∑ j, ∑ k, (∑ i, M i j * M' i k) • μ (e j) (e' k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_smul).symm
    _ = ∑ j, μ (e j) (e' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hs, ite_smul, one_smul, zero_smul]
        simp

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem casimir_comm (N : Submodule K (Matrix κ κ K)) (B : LinearMap.BilinForm K N)
    (hs : ∀ x y, B x y = B y x) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ e e' : Fin (Module.finrank K N) → N,
      (∀ i j, B (e i) (e' j) = if i = j then 1 else 0) ∧
      ∀ (h : GL κ K) (hN : ∀ x ∈ N, h.val * x * h⁻¹.val ∈ N),
        (∀ x y : N, B ⟨_, hN x.1 x.2⟩ ⟨_, hN y.1 y.2⟩ = B x y) →
        h.val * (∑ i, (e i).1 * (e' i).1) = (∑ i, (e i).1 * (e' i).1) * h.val := by
  obtain ⟨e, e', hd, hx, hy⟩ := dual_pair B hs hn
  refine ⟨e, e', hd, fun h hN hB => ?_⟩
  let μ : N →ₗ[K] N →ₗ[K] Matrix κ κ K :=
    (LinearMap.mul K (Matrix κ κ K)).compl₁₂ N.subtype N.subtype
  have hμ : ∀ a b : N, μ a b = a.1 * b.1 := fun a b => rfl
  have h1 : h⁻¹.val * h.val = 1 := by rw [← Units.val_mul]; simp
  have key := casimir_sum_eq_of_dual_bases B e e' (fun i => ⟨_, hN (e i).1 (e i).2⟩) (fun i => ⟨_, hN (e' i).1 (e' i).2⟩)
    hx hy (fun i j => by rw [hB]; exact hd i j) μ
  simp only [hμ] at key
  have e2 : ∀ u v : Matrix κ κ K, (h.val * u * h⁻¹.val) * (h.val * v * h⁻¹.val) = h.val * (u * v) * h⁻¹.val := by
    intro u v
    calc (h.val * u * h⁻¹.val) * (h.val * v * h⁻¹.val)
        = h.val * u * (h⁻¹.val * h.val) * v * h⁻¹.val := by simp only [mul_assoc]
      _ = h.val * (u * v) * h⁻¹.val := by rw [h1]; simp only [mul_assoc, mul_one]
  simp only [e2] at key
  rw [← Finset.sum_mul, ← Finset.mul_sum] at key
  have key2 := congrArg (· * h.val) key
  simp only at key2
  rwa [mul_assoc, h1, mul_one] at key2

end

end AutomorphyLifting.Q.CartanCriterionCasimir
end
end
section

open scoped Matrix
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.CartanCriterionCasimir

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

abbrev BigMat (ι K : Type) := Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K

def shapeS : Submodule K (BigMat ι K) where
  carrier := {m | (∀ a b, m (Sum.inr a) b = 0) ∧ ∀ b, m b (Sum.inr 1) = 0}
  add_mem' := fun {a b} ha hb => ⟨fun x y => by simp [ha.1, hb.1], fun x => by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c a ha => ⟨fun x y => by simp [ha.1], fun x => by simp [ha.2]⟩

theorem shape_mul {x y : BigMat ι K} (hx : x ∈ shapeS) (hy : y ∈ shapeS) : x * y ∈ shapeS :=
  ⟨fun a b => by simp [Matrix.mul_apply, hx.1], fun b => by simp [Matrix.mul_apply, hy.2]⟩

theorem shape_pow {x : BigMat ι K} (hx : x ∈ shapeS) (n : ℕ) : x ^ (n + 1) ∈ shapeS := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ]; exact shape_mul ih hx

theorem p_mul (x y : BigMat ι K) (hy : ∀ a j, y (Sum.inr a) (Sum.inl j) = 0) :
    pLin (x * y) = pLin x * pLin y := by
  ext i j
  simp [pLin, Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, hy]

theorem p_mul_shape (x : BigMat ι K) {y : BigMat ι K} (hy : y ∈ shapeS) :
    pLin (x * y) = pLin x * pLin y := p_mul x y fun a j => hy.1 a _

theorem p_pow {x : BigMat ι K} (hx : x ∈ shapeS) (n : ℕ) :
    pLin (x ^ (n + 1)) = (pLin x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, p_mul_shape _ hx, ih]; exact (pow_succ _ _).symm

theorem p_nilp {x : BigMat ι K} (hx : x ∈ shapeS) (hn : IsNilpotent x) : IsNilpotent (pLin x) := by
  obtain ⟨n, hn⟩ := hn
  refine ⟨n + 1, ?_⟩
  rw [← p_pow hx, pow_succ, hn, zero_mul, map_zero]

theorem affine_matrix_inr_inl (g : Matrix ι ι K) (w : ι → K) (a : Fin 2) (j : ι) :
    affineBlockMatrix g w (Sum.inr a) (Sum.inl j) = 0 := rfl

theorem p_aff (g : Matrix ι ι K) (w : ι → K) : pLin (affineBlockMatrix g w) = g := by
  ext i j
  rfl

theorem aff_sub_shape (g : Matrix ι ι K) (w : ι → K) (hu : Unip (affineBlockMatrix g w)) :
    affineBlockMatrix g w - 1 ∈ shapeS := by
  set u := affineBlockMatrix g w - 1 with hudef
  have hrow : ∀ b, u (Sum.inr 1) b = if b = Sum.inr 1 then (g.det⁻¹ - 1) else 0 := by
    rintro (j | a)
    · simp [u, affineBlockMatrix, Matrix.one_apply]
    · fin_cases a <;> simp [u, affineBlockMatrix, Matrix.one_apply]
  have hp : ∀ n : ℕ, (u ^ n) (Sum.inr 1) (Sum.inr 1) = (g.det⁻¹ - 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp only [hrow]
      simp [ih, pow_succ']
  obtain ⟨n, hn⟩ := hu
  have h0 := hp n
  rw [hn] at h0
  have hd : g.det⁻¹ - 1 = 0 := by
    have h1 : (g.det⁻¹ - 1) ^ n = 0 := by simpa using h0.symm
    exact (show IsNilpotent (g.det⁻¹ - 1) from ⟨n, h1⟩).eq_zero
  have hd' : g.det⁻¹ = 1 := sub_eq_zero.1 hd
  refine ⟨?_, ?_⟩
  · rintro a (j | b)
    · simp [u, affineBlockMatrix, Matrix.one_apply]
    · fin_cases a <;> fin_cases b <;> simp [u, affineBlockMatrix, Matrix.one_apply, hd']
  · rintro (i | a)
    · simp [u, affineBlockMatrix, Matrix.one_apply]
    · fin_cases a <;> simp [u, affineBlockMatrix, Matrix.one_apply, hd']

theorem truncated_log_mem_shapeS {u : BigMat ι K} (hu : u - 1 ∈ shapeS) : unipotentLog₃ u ∈ shapeS :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (shape_pow hu j)

theorem noriLieAlgebra_shape (G : Set (GL ι K)) (c : GL ι K → ι → K) (Gh : Set (GL (ι ⊕ Fin 2) K))
    (hGh : Gh = affSet G c) : noriLieAlgebra Gh ≤ shapeS := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨u, hu, hU, rfl⟩
  rw [hGh] at hu
  obtain ⟨g, _, he⟩ := hu
  rw [he] at hU ⊢
  exact truncated_log_mem_shapeS (aff_sub_shape _ _ hU)

theorem exists_lift (G : Set (GL ι K)) (c : GL ι K → ι → K) (Gh : Set (GL (ι ⊕ Fin 2) K))
    (hGh : Gh = affSet G c) {g : GL ι K} (hg : g ∈ G) :
    ∃ h ∈ Gh, h.val = affineBlockMatrix g.val (c g) := by
  have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have hdet : (affineBlockMatrix g.val (c g)).det ≠ 0 := by
    rw [affineBlockMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, hd]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_, rfl⟩
  rw [hGh]
  exact ⟨g, hg, rfl⟩

theorem p_conj {x : BigMat ι K} {h : GL (ι ⊕ Fin 2) K} {g : GL ι K} {w : ι → K}
    (hh : h.val = affineBlockMatrix g.val w) (hx : x ∈ shapeS) :
    pLin (h.val * x * h⁻¹.val) = g.val * pLin x * g⁻¹.val := by
  have h1 : h⁻¹.val * h.val = 1 := by rw [← Units.val_mul]; simp
  have g1 : g.val * g⁻¹.val = 1 := by rw [← Units.val_mul]; simp
  have a := p_mul_shape h.val hx
  have b := p_mul (h.val * x * h⁻¹.val) h.val (fun a j => by rw [hh]; exact affine_matrix_inr_inl _ _ a j)
  have e : h.val * x * h⁻¹.val * h.val = h.val * x := by rw [mul_assoc, h1, mul_one]
  rw [e, a] at b
  have hp : pLin h.val = g.val := by rw [hh, p_aff]
  rw [hp] at b
  rw [b, mul_assoc (pLin _) g.val g⁻¹.val, g1, mul_one]

theorem aff_entry (g : Matrix ι ι K) (w : ι → K) {Z : BigMat ι K} (hZ : Z ∈ shapeS) (a : K)
    (hZ1 : pLin Z = Matrix.scalar ι a) (hc : affineBlockMatrix g w * Z = Z * affineBlockMatrix g w) :
    g *ᵥ (fun i => Z (Sum.inl i) (Sum.inr 0)) = a • w + fun i => Z (Sum.inl i) (Sum.inr 0) := by
  ext i
  have e := congrFun (congrFun hc (Sum.inl i)) (Sum.inr 0)
  have hZij : ∀ k, Z (Sum.inl i) (Sum.inl k) = if i = k then a else 0 := by
    intro k
    have h2 : pLin Z i k = if i = k then a else 0 := by
      rw [hZ1]; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    exact h2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at e
  simp only [hZij, hZ.1, mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_two, hZ.2,
    zero_mul] at e
  simpa [Matrix.mulVec, dotProduct, affineBlockMatrix] using e

end AutomorphyLifting.Q.CartanCriterionCasimir
end
end
section

open scoped Matrix

noncomputable section
namespace AutomorphyLifting.Q.CartanCriterionCasimir

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem trace_conj (g : GL ι K) (u v : Matrix ι ι K) :
    ((g.val * u * g⁻¹.val) * (g.val * v * g⁻¹.val)).trace = (u * v).trace := by
  have h1 : g⁻¹.val * g.val = 1 := by rw [← Units.val_mul]; simp
  have e : (g.val * u * g⁻¹.val) * (g.val * v * g⁻¹.val) = g.val * (u * v) * g⁻¹.val := by
    calc (g.val * u * g⁻¹.val) * (g.val * v * g⁻¹.val)
        = g.val * u * (g⁻¹.val * g.val) * v * g⁻¹.val := by simp only [mul_assoc]
      _ = g.val * (u * v) * g⁻¹.val := by rw [h1]; simp only [mul_assoc, mul_one]
  rw [e, Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul]

def blockTraceForm (N : Submodule K (BigMat ι K)) : LinearMap.BilinForm K N :=
  LinearMap.mk₂ K (fun x y => (pLin x.1 * pLin y.1).trace)
    (fun a b c => by simp [add_mul, Matrix.trace_add])
    (fun r a b => by simp [Matrix.trace_smul])
    (fun a b c => by simp [mul_add, Matrix.trace_add])
    (fun r a b => by simp [Matrix.trace_smul])

theorem blockTraceForm_apply (N : Submodule K (BigMat ι K)) (x y : N) :
    blockTraceForm N x y = (pLin x.1 * pLin y.1).trace := rfl

variable [IsAlgClosed K] [CharZero K]

theorem isCob_of_injOn_noriLieAlgebra_casimir (h1 : PropE1) (h2 : PropE2) (hR : PropR) (G : Subgroup (GL ι K))
    (c : GL ι K → ι → K) (Gh : Subgroup (GL (ι ⊕ Fin 2) K))
    (hGh : (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c) (hS : SpanAll (G : Set (GL ι K)))
    (hne : noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)) ≠ ⊥)
    (hinj : Set.InjOn pLin ((noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)) : Set (Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K)))) :
    IsCob (G : Set (GL ι K)) c := by
  set N := noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)) with hNdef
  have hNS : N ≤ shapeS := noriLieAlgebra_shape _ c _ hGh
  have hE2 := h2 (ι ⊕ Fin 2) K Gh
  have hNrm : ∀ h ∈ Gh, ∀ x ∈ N, h.val * x * h⁻¹.val ∈ N := by
    intro h hh x hx
    refine hE2.2 h ?_ x hx
    rintro g' rfl k hk
    exact Gh.mul_mem (Gh.mul_mem hh hk) (Gh.inv_mem hh)
  let P : Submodule K (Matrix ι ι K) := N.map pLin
  have hPLie : ∀ a ∈ P, ∀ b ∈ P, a * b - b * a ∈ P := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y - y * x, hE2.1 x hx y hy, by
      rw [map_sub, p_mul_shape _ (hNS hy), p_mul_shape _ (hNS hx)]⟩
  have hPnil : P ≤ Submodule.span K {x | x ∈ P ∧ IsNilpotent x} := by
    show N.map pLin ≤ _
    rw [hNdef, noriLieAlgebra, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hxg, rfl⟩
    have hxN : x ∈ N := Submodule.subset_span hxg
    obtain ⟨u, _, hU, rfl⟩ := hxg
    exact Submodule.subset_span ⟨⟨_, hxN, rfl⟩,
      p_nilp (hNS hxN) ((h1 (ι ⊕ Fin 2) (Fin 2) K).1 _ hU).1⟩
  have hPG : ∀ g ∈ (G : Set (GL ι K)), ∀ a ∈ P, g.val * a * g⁻¹.val ∈ P := by
    rintro g hg _ ⟨x, hx, rfl⟩
    obtain ⟨h, hh, he⟩ := exists_lift _ c _ hGh hg
    exact ⟨_, hNrm h hh x hx, p_conj he (hNS hx)⟩
  have hRR := hR ι K P G hPLie hPnil hPG hS
  have hs : ∀ x y : N, blockTraceForm N x y = blockTraceForm N y x := fun x y => by
    rw [blockTraceForm_apply, blockTraceForm_apply, Matrix.trace_mul_comm]
  have hn : ∀ x : N, (∀ y, blockTraceForm N x y = 0) → x = 0 := by
    intro x hx
    have hp : pLin x.1 = 0 := hRR _ ⟨x.1, x.2, rfl⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      exact hx ⟨y, hy⟩)
    refine Subtype.ext (hinj x.2 N.zero_mem ?_)
    rw [hp]; simp
  obtain ⟨e, e', hd, hcomm⟩ := casimir_comm N (blockTraceForm N) hs hn
  set Z : BigMat ι K := ∑ i, (e i).1 * (e' i).1 with hZ
  have hZS : Z ∈ shapeS := Submodule.sum_mem _ fun i _ => shape_mul (hNS (e i).2) (hNS (e' i).2)
  have hZc : ∀ g ∈ (G : Set (GL ι K)), affineBlockMatrix g.val (c g) * Z = Z * affineBlockMatrix g.val (c g) := by
    intro g hg
    obtain ⟨h, hh, he⟩ := exists_lift _ c _ hGh hg
    rw [← he]
    refine hcomm h (hNrm h hh) fun x y => ?_
    rw [blockTraceForm_apply, blockTraceForm_apply]
    show (pLin (h.val * x.1 * h⁻¹.val) * pLin (h.val * y.1 * h⁻¹.val)).trace = _
    rw [p_conj he (hNS x.2), p_conj he (hNS y.2), trace_conj]
  have hpc : ∀ g ∈ (G : Set (GL ι K)), g.val * pLin Z = pLin Z * g.val := by
    intro g hg
    have e1 := congrArg pLin (hZc g hg)
    rw [p_mul_shape _ hZS, p_mul _ _ (fun a j => affine_matrix_inr_inl _ _ a j), p_aff] at e1
    exact e1
  have hall : ∀ m : Matrix ι ι K, m * pLin Z = pLin Z * m := by
    intro m
    have hm : m ∈ Submodule.span K ((fun g : GL ι K => g.val) '' (G : Set (GL ι K))) := by
      rw [hS]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => obtain ⟨g, hg, rfl⟩ := hm; exact hpc g hg
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_single (M := pLin Z)
    (fun i j _ => hall _)
  have htr : (pLin Z).trace = (Module.finrank K N : K) := by
    rw [hZ, map_sum, Matrix.trace_sum]
    have : ∀ i, (pLin ((e i).1 * (e' i).1)).trace = 1 := by
      intro i
      rw [p_mul_shape _ (hNS (e' i).2), ← blockTraceForm_apply, hd]; simp
    simp [this]
  have hfr : (Module.finrank K N : K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hfr
    rw [← htr, ← ha]
    simp
  refine ⟨a⁻¹ • fun i => Z (Sum.inl i) (Sum.inr 0), fun g hg => ?_⟩
  have key := aff_entry g.val (c g) hZS a ha.symm (hZc g hg)
  rw [Matrix.mulVec_smul, key, smul_add, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  simp

end AutomorphyLifting.Q.CartanCriterionCasimir

namespace AutomorphyLifting.Q

theorem propCas_of (h1 : PropE1) (h2 : PropE2) (hR : PropR) : CasimirCoboundary := by
  intro ι K _ _ _ _ _ G c Gh _ hGh hS hne hinj
  exact CartanCriterionCasimir.isCob_of_injOn_noriLieAlgebra_casimir h1 h2 hR G c Gh hGh hS hne hinj

end AutomorphyLifting.Q

end
end
section

open scoped Matrix Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.AffineGroupTranslations
open UltralimitCocycles

section LogNe
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem truncated_log_ne_zero {u : Matrix ι ι K} (hu : Unip u) (h1 : u ≠ 1) : unipotentLog₃ u ≠ 0 := by
  intro e
  apply h1
  have hm : Fintype.card ι ≠ 0 := by
    intro h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    exact h1 (Subsingleton.elim _ _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set x : Matrix ι ι K := u - 1 with hx
  have hxn : IsNilpotent x := hu
  set y : Matrix ι ι K := ∑ j ∈ Finset.range m, (((-1 : K) ^ (j + 1) / (((j + 1 : ℕ) : K) + 1))) • x ^ j
    with hy
  have hlog : unipotentLog₃ u = x * (1 + x * y) := by
    unfold unipotentLog₃
    rw [hm, Finset.sum_range_succ', mul_add, mul_one, add_comm, hy, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp [← hx]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← hx, pow_succ' x (j + 1), pow_succ' x j]
  have hc : Commute x y := by
    refine Commute.sum_right _ _ _ fun j _ => ?_
    exact ((Commute.refl x).pow_right j).smul_right _
  have hun : IsUnit (1 + x * y) := (hc.isNilpotent_mul_right hxn).isUnit_one_add
  rw [hlog] at e
  have hx0 : x = 0 := (IsUnit.mul_left_eq_zero hun).1 e
  exact sub_eq_zero.1 hx0

end LogNe

section Up
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
  {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

theorem p_lim (a : ∀ j, GL (ι ⊕ Fin 2) (k j)) :
    pLin (entrywiseLimitGL π a).val = entrywiseLimit π fun j => pLin (a j).val := by
  ext i i'
  rfl

theorem lift_eig (hup : LarsenPinkRootElements.IsUltraproduct U π) {L Lh : ∀ j, Set (GL (ι ⊕ Fin 2) (k j))}
    (hl : ∀ j, ∀ h ∈ Lh j, ∃ x ∈ L j, pLin x.val = pLin h.val)
    (hd : ∀ g ∈ upGrp U π L, (pLin g.val - 1).det = 0) :
    ∀ g ∈ upGrp U π Lh, (pLin g.val - 1).det = 0 := by
  intro g hg
  obtain ⟨a, rfl⟩ := entrywiseLimitGL_surjective hup g
  have ha := (entrywiseLimitGL_mem_upGrp_iff hup _ _).1 hg
  have hch : ∀ j, ∃ x : GL (ι ⊕ Fin 2) (k j), a j ∈ Lh j → x ∈ L j ∧ pLin x.val = pLin (a j).val :=
    fun j => by
      by_cases e : a j ∈ Lh j
      · obtain ⟨x, hx, ex⟩ := hl j _ e
        exact ⟨x, fun _ => ⟨hx, ex⟩⟩
      · exact ⟨1, fun h => (e h).elim⟩
  choose x hx using hch
  have hxm : entrywiseLimitGL π x ∈ upGrp U π L := (entrywiseLimitGL_mem_upGrp_iff hup _ _).2 (ha.mono fun j h => (hx j h).1)
  have e : pLin (entrywiseLimitGL π x).val = pLin (entrywiseLimitGL π a).val := by
    rw [p_lim, p_lim]
    exact (mlim_eq_iff_eventually_eq hup _ _).2 (ha.mono fun j h => (hx j h).2)
  rw [← e]
  exact hd _ hxm

theorem dim_single {σ : Type} {S : Set (σ → K)} {s : σ → K} (h : S ⊆ {s}) {a : ℕ} (ha : 1 ≤ a) :
    LarsenPinkRootElements.DimLt S a := by
  intro f
  let i0 : Fin a := ⟨0, ha⟩
  refine ⟨MvPolynomial.X i0 - MvPolynomial.C (MvPolynomial.eval s (f i0)), ?_, ?_⟩
  · intro e
    have := congrArg (MvPolynomial.eval fun _ => MvPolynomial.eval s (f i0) + 1) e
    simp at this
  · intro t ht
    obtain rfl : t = s := h ht
    simp

theorem lift_ne (hup : LarsenPinkRootElements.IsUltraproduct U π) {L Lh : ∀ j, Set (GL (ι ⊕ Fin 2) (k j))}
    {H : ∀ j, Set (GL ι (k j))} {c : ∀ j, GL ι (k j) → ι → k j}
    (hL : ∀ j, ∀ x ∈ L j, ∃ g ∈ H j, x = FixedSquareZeroPerturbation.affineBlockGL g 0)
    (hLh : ∀ j, ∀ g ∈ H j, FixedSquareZeroPerturbation.affineBlockGL g 0 ∈ L j → FixedSquareZeroPerturbation.affineBlockGL g (c j g) ∈ Lh j)
    {a : ℕ} (ha : 1 ≤ a) (hd : ¬ LarsenPinkRootElements.DimLt (stGrp U π L) a) : ∃ x ∈ upGrp U π Lh, x ≠ 1 := by
  by_contra hc
  push Not at hc
  refine hd (dim_single (s := fun ij => (1 : GL (ι ⊕ Fin 2) K).val ij.1 ij.2) ?_ ha)
  rw [← up_coord hup]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨b, rfl⟩ := entrywiseLimitGL_surjective hup z
  have hb := (entrywiseLimitGL_mem_upGrp_iff hup _ _).1 hz
  have hch : ∀ j, ∃ g : GL ι (k j), b j ∈ L j → g ∈ H j ∧ b j = FixedSquareZeroPerturbation.affineBlockGL g 0 := fun j => by
    by_cases e : b j ∈ L j
    · obtain ⟨g, hg, eg⟩ := hL j _ e
      exact ⟨g, fun _ => ⟨hg, eg⟩⟩
    · exact ⟨1, fun h => (e h).elim⟩
  choose g hg using hch
  have h1 : entrywiseLimitGL π (fun j => FixedSquareZeroPerturbation.affineBlockGL (g j) (c j (g j))) ∈ upGrp U π Lh :=
    (entrywiseLimitGL_mem_upGrp_iff hup _ _).2 (hb.mono fun j h => hLh j _ (hg j h).1 ((hg j h).2 ▸ h))
  have h2 := (entrywiseLimitGL_eq_iff hup _ _).1 ((hc _ h1).trans entrywiseLimitGL_one.symm)
  have h3 : entrywiseLimitGL π b = 1 := by
    refine Eq.trans ((entrywiseLimitGL_eq_iff hup _ (fun _ => 1)).2 ?_) entrywiseLimitGL_one
    filter_upwards [hb, h2] with j e1 e2
    have e3 : g j = 1 := by
      have := congrArg (fun h : GL (ι ⊕ Fin 2) (k j) => pLin h.val) e2
      simp only [pLin_affine_gl_val] at this
      exact Units.ext (this.trans (by ext i i'; simp [pLin, Matrix.toBlocks₁₁, Matrix.one_apply]))
    rw [(hg j e1).2, e3]
    exact affine_gl_one_zero
  rw [h3]
  rfl

end Up

section U2
variable {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ → ℕ} [∀ j, Fact (l j).Prime] {K : Type}
  [Field K] [CharZero K] {U : Ultrafilter ℕ} {π : (∀ j, kl (l j)) →+* K}

theorem exists_unip (hU2 : PropU2) (hup : LarsenPinkRootElements.IsUltraproduct U π) (hl : Tendsto l U atTop)
    (S : ∀ j, Subgroup (GL ι (kl (l j)))) (hf : ∀ j, Finite (S j))
    (a : ∀ j, GL ι (kl (l j))) (ha : ∀ j, a j ∈ S j) (ho : ∀ j, l j ∣ orderOf (a j)) :
    ∃ u ∈ upGrp U π (fun j => (S j : Set (GL ι (kl (l j))))), Unip u.val ∧ u ≠ 1 := by
  obtain ⟨hJ, hS⟩ := hU2 ι l K U π S hup hf hl
  have hm : entrywiseLimitGL π a ∈ upGrp U π (fun j => (S j : Set (GL ι (kl (l j))))) :=
    (entrywiseLimitGL_mem_upGrp_iff hup _ _).2 (Eventually.of_forall ha)
  obtain ⟨s, _, u, hu, e, _, hss, hun⟩ := hJ _ hm
  refine ⟨u, hu, hun, ?_⟩
  rintro rfl
  rw [mul_one] at e
  have h1 : limitMatrix₃ π a = s.val := by
    rw [← e]
    rfl
  obtain ⟨j, hj⟩ := (hS a ha (h1 ▸ hss)).exists
  exact hj (ho j)

end U2
end AutomorphyLifting.Q.AffineGroupTranslations
end
end
section

open scoped Matrix Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.AffineGroupTranslations
open UltralimitCocycles

section Core
variable {n : ℕ} {l : ℕ → ℕ} [∀ j, Fact (l j).Prime] {K : Type} [Field K] [IsAlgClosed K]
  [CharZero K] {U : Ultrafilter ℕ} {π : (∀ j, kl (l j)) →+* K}

theorem upset_graph (hup : LarsenPinkRootElements.IsUltraproduct U π) (H : ∀ j, Subgroup (GL (Fin n) (kl (l j))))
    (hf : ∀ j, Finite (H j)) (c : ∀ j, GL (Fin n) (kl (l j)) → Fin n → kl (l j))
    (hc : ∀ j, IsCoc (H j : Set (GL (Fin n) (kl (l j)))) (c j))
    (norms_le_uniformBound : Tendsto (fun j => (Nat.card (H j) : ℝ)) U atTop) :
    UltraproductFiniteGroups U π (fun j => graphS (H j) (c j) (hc j)) := by
  refine ⟨hup, fun j => ?_, fun j => det_graphS _ _ _, ?_⟩
  · have := hf j
    exact finite_graphS _ _ _
  · have : subgroupCardSeq (fun j => graphS (H j) (c j) (hc j)) = fun j => (Nat.card (H j) : ℝ) :=
      funext fun j => by simp only [subgroupCardSeq, card_graphS]
    rw [this]
    exact norms_le_uniformBound

theorem step_trans (hT : PropT) (hCaseI : PropCaseI) (hExt : PropExt) (hX4 : PropX4)
    (hX5 : PropX5) (hU1 : PropU1) (hU2 : PropU2) (hup : LarsenPinkRootElements.IsUltraproduct U π) (hl : Tendsto l U atTop)
    (H : ∀ j, Subgroup (GL (Fin n) (kl (l j)))) (hf : ∀ j, Finite (H j))
    (c : ∀ j, GL (Fin n) (kl (l j)) → Fin n → kl (l j))
    (hc : ∀ j, IsCoc (H j : Set (GL (Fin n) (kl (l j)))) (c j))
    (norms_le_uniformBound : Tendsto (fun j => (Nat.card (H j) : ℝ)) U atTop)
    (hspan : SpanAll (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j))))))
    {G' : Subgroup (GL (Fin n) K)}
    (hG' : (G' : Set (GL (Fin n) K)) = upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j)))))
    {c' : GL (Fin n) K → Fin n → K} (hc' : IsCoc (G' : Set (GL (Fin n) K)) c')
    {Gh' : Subgroup (GL (Fin n ⊕ Fin 2) K)}
    (hGh' : (Gh' : Set (GL (Fin n ⊕ Fin 2) K)) = upGrp U π fun j =>
      (graphS (H j) (c j) (hc j) : Set (GL (Fin n ⊕ Fin 2) (kl (l j)))))
    (hGa : (Gh' : Set (GL (Fin n ⊕ Fin 2) K)) = affSet (G' : Set (GL (Fin n) K)) c')
    (htr : ∀ w, ∃ h ∈ zClosure (Gh' : Set (GL (Fin n ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w) : False := by
  classical
  let Gh : ∀ j, Subgroup (GL (Fin n ⊕ Fin 2) (kl (l j))) := fun j => graphS (H j) (c j) (hc j)
  let L0 : ∀ j, Subgroup (GL (Fin n ⊕ Fin 2) (kl (l j))) := fun j => graphS (H j) 0 (isCoc_zero _)
  have hUP : UltraproductFiniteGroups U π Gh := upset_graph hup H hf c hc norms_le_uniformBound
  have hUP0 : UltraproductFiniteGroups U π L0 := upset_graph hup H hf (fun _ => 0) (fun _ => isCoc_zero _) norms_le_uniformBound
  have hcard : subgroupCardSeq L0 = subgroupCardSeq Gh := funext fun j => by simp only [subgroupCardSeq, L0, Gh, card_graphS]
  have c1 : ∀ j, (Gh j : Set (GL (Fin n ⊕ Fin 2) (kl (l j)))) = affSet (H j : Set _) (c j) :=
    fun j => coe_graphS _ _ _
  have c0 : ∀ j, (L0 j : Set (GL (Fin n ⊕ Fin 2) (kl (l j)))) = affSet (H j : Set _) 0 :=
    fun j => coe_graphS _ _ _
  obtain ⟨ρ, a, hρ, ha, hBd, hD⟩ := hExt (Fin n ⊕ Fin 2) (fun j => kl (l j)) K U π Gh hUP
  obtain ⟨ρ', a', hρ', ha', hBd', hL⟩ := hExt (Fin n ⊕ Fin 2) (fun j => kl (l j)) K U π L0 hUP0
  rw [hcard] at hBd' hL
  have hlt : ρ < ρ' := by
    obtain ⟨D, hDn, h1, h2, h3, h4⟩ := hD ρ' hρ'
    have h5 := hX4 (Fin n) (fun j => kl (l j)) K U π H c Gh L0 D ρ ρ' ρ' a hUP hc c1 c0 hspan
      (hGh' ▸ htr) hρ' ha hBd' hDn h1 h2 h3 h4
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have h6 : ρ * a < ρ' * a := by nlinarith
    exact lt_of_mul_lt_mul_right h6 ha0.le
  obtain ⟨L, hLn, i1, i2, i3, i4⟩ := hL ((ρ' - ρ) / 2) (by linarith)
  choose Lh hLh using fun j => exists_lift (c1 j) (c0 j) (hLn j).1
  by_cases hx : ∃ g ∈ upGrp U π (fun j => (L j : Set (GL (Fin n ⊕ Fin 2) (kl (l j))))),
      (pLin g.val - 1).det ≠ 0
  · exact hX5 (Fin n) (fun j => kl (l j)) K U π H c Gh L0 L Lh ρ ρ' ((ρ' - ρ) / 2) a' hUP hc c1 c0
      hspan hlt (by linarith) (by linarith) hBd hBd' hLn i1 i2 i3 i4 hLh hx
  push Not at hx
  obtain ⟨-, hsub, hnr, -, -⟩ := hU1 (Fin n ⊕ Fin 2) (fun j => kl (l j)) K U π hup
  obtain ⟨D', hD'⟩ := hsub Lh
  have hsubL : ∀ j, Lh j ≤ Gh j := fun j y hy => by
    have : y ∈ (Lh j : Set (GL (Fin n ⊕ Fin 2) (kl (l j)))) := hy
    rw [hLh j] at this
    exact this.1
  have hle : D' ≤ Gh' := by
    rw [← SetLike.coe_subset_coe, hD', hGh']
    exact fun x hx => LarsenPinkRootElements.LarsenPinkInequality₂.st_mono (fun j => Set.image_mono (hsubL j)) hx
  have hnrm : NormalisesSet (Gh' : Set (GL (Fin n ⊕ Fin 2) K)) (D' : Set (GL (Fin n ⊕ Fin 2) K)) := by
    rw [hGh', hD']
    exact hnr _ _ fun j => normalisesSet_lift (c1 j) (c0 j) (hLn j).1 (hLn j).2 (hLh j)
  have hfin : ∀ j, Finite (Lh j) := fun j => by
    have := hUP.fin j
    exact Finite.of_injective (Subgroup.inclusion (hsubL j)) (Subgroup.inclusion_injective _)
  have hJ : JordanC (D' : Set (GL (Fin n ⊕ Fin 2) K)) := by
    rw [hD']
    exact (hU2 (Fin n ⊕ Fin 2) l K U π Lh hup hfin hl).1
  have hne : D' ≠ ⊥ := by
    obtain ⟨x, hx1, hx2⟩ := lift_ne (K := K) (U := U) (π := π)
      (L := fun j => (L j : Set (GL (Fin n ⊕ Fin 2) (kl (l j)))))
      (Lh := fun j => (Lh j : Set (GL (Fin n ⊕ Fin 2) (kl (l j)))))
      (H := fun j => (H j : Set (GL (Fin n) (kl (l j))))) (c := c) hup
      (fun j x hx => of_L0 (c0 j) ((hLn j).1 hx))
      (fun j g hg hm => by
        rw [hLh j]
        exact ⟨(order_graphS _ _ _ hg).1, _, hm, by rw [AffineGroupTranslations.pLin_affine_gl_val, AffineGroupTranslations.pLin_affine_gl_val]⟩) ha' i3
    intro e
    rw [← hD', e] at hx1
    exact hx2 (Subgroup.mem_bot.1 hx1)
  have hdet := lift_eig (K := K) (U := U) (π := π)
    (L := fun j => (L j : Set (GL (Fin n ⊕ Fin 2) (kl (l j)))))
    (Lh := fun j => (Lh j : Set (GL (Fin n ⊕ Fin 2) (kl (l j))))) hup
    (fun j h hh => by
      rw [hLh j] at hh
      exact hh.2) hx
  have hsp : SpanAll (G' : Set (GL (Fin n) K)) := by
    rw [hG']
    exact hspan
  have htrD := (hT (Fin n) K G' c' Gh' hc' hGa hsp).2 htr D' hle hnrm hne
  exact hCaseI (Fin n) K G' c' Gh' D' hc' hGa hsp hle hnrm hJ htrD
    fun g hg => hdet g (hD' ▸ hg)

theorem core_absurd (hCas : CasimirCoboundary) (hT : PropT) (hCaseI : PropCaseI) (hExt : PropExt)
    (hX4 : PropX4) (hX5 : PropX5) (hU1 : PropU1) (hU2 : PropU2) (hBurnsideSubalgebraEqTop : BurnsideIrreducibleSpans)
    (hup : LarsenPinkRootElements.IsUltraproduct U π) (hl : Tendsto l U atTop)
    (H : ∀ j, Subgroup (GL (Fin n) (kl (l j)))) (hf : ∀ j, Finite (H j))
    (hirr : ∀ j, ActsIrreducibly₂ (H j)) (c : ∀ j, GL (Fin n) (kl (l j)) → Fin n → kl (l j))
    (hc : ∀ j, IsCoc (H j : Set (GL (Fin n) (kl (l j)))) (c j))
    (hnc : ∀ j, ¬ IsCob (H j : Set (GL (Fin n) (kl (l j)))) (c j))
    (a : ∀ j, GL (Fin n) (kl (l j))) (ha : ∀ j, a j ∈ H j) (ho : ∀ j, orderOf (a j) = l j) :
    False := by
  classical
  have norms_le_uniformBound : Tendsto (fun j => (Nat.card (H j) : ℝ)) U atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop.comp hl)
    have := hf j
    have h1 : orderOf (a j) ∣ Nat.card (H j) := Subgroup.orderOf_dvd_natCard _ (ha j)
    rw [ho] at h1
    show (l j : ℝ) ≤ (Nat.card (H j) : ℝ)
    exact_mod_cast Nat.le_of_dvd Nat.card_pos h1
  obtain ⟨-, hsub, -, hsp, hcc⟩ := hU1 (Fin n) (fun j => kl (l j)) K U π hup
  obtain ⟨-, hsub2, -, -, -⟩ := hU1 (Fin n ⊕ Fin 2) (fun j => kl (l j)) K U π hup
  have hspan : SpanAll (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j))))) :=
    hsp _ fun j => hBurnsideSubalgebraEqTop n (l j) (H j) (hirr j)
  obtain ⟨c', hc', hgr, -, hdown⟩ := hcc (fun j => (H j : Set (GL (Fin n) (kl (l j))))) c hc
  obtain ⟨G', hG'⟩ := hsub H
  obtain ⟨Gh', hGh'⟩ := hsub2 fun j => graphS (H j) (c j) (hc j)
  have hcoe : (fun j => (graphS (H j) (c j) (hc j) : Set (GL (Fin n ⊕ Fin 2) (kl (l j))))) =
      fun j => affSet (H j : Set (GL (Fin n) (kl (l j)))) (c j) := funext fun j => coe_graphS _ _ _
  have hGa : (Gh' : Set (GL (Fin n ⊕ Fin 2) K)) = affSet (G' : Set (GL (Fin n) K)) c' := by
    rw [hGh', hcoe, hgr, hG']
  have hcG : IsCoc (G' : Set (GL (Fin n) K)) c' := by
    rw [hG']
    exact hc'
  have hsG : SpanAll (G' : Set (GL (Fin n) K)) := by
    rw [hG']
    exact hspan
  obtain ⟨u, hu, hun, hu1⟩ := exists_unip (K := K) (U := U) (π := π) hU2 hup hl
    (fun j => graphS (H j) (c j) (hc j))
    (fun j => by
      have := hf j
      exact finite_graphS _ _ _)
    (fun j => FixedSquareZeroPerturbation.affineBlockGL (a j) (c j (a j))) (fun j => (order_graphS _ _ _ (ha j)).1)
    (fun j => by rw [(order_graphS _ _ (hc j) (ha j)).2, ho])
  have hne : noriLieAlgebra (Gh' : Set (GL (Fin n ⊕ Fin 2) K)) ≠ ⊥ := by
    intro e
    have h1 : unipotentLog₃ u.val ∈ noriLieAlgebra (Gh' : Set (GL (Fin n ⊕ Fin 2) K)) :=
      Submodule.subset_span ⟨u, hGh' ▸ hu, hun, rfl⟩
    rw [e] at h1
    exact truncated_log_ne_zero hun (fun e' => hu1 (Units.ext e')) (Submodule.mem_bot _ |>.1 h1)
  by_cases hinj : Set.InjOn pLin
      ((noriLieAlgebra (Gh' : Set (GL (Fin n ⊕ Fin 2) K)) : Set (Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) K)))
  · have hcob := hCas (Fin n) K G' c' Gh' hcG hGa hsG hne hinj
    rw [hG'] at hcob
    obtain ⟨j, hj⟩ := (hdown hcob).exists
    exact hnc j hj
  · rw [Set.InjOn] at hinj
    push Not at hinj
    obtain ⟨y1, h1, y2, h2, e, ne⟩ := hinj
    have htr := (hT (Fin n) K G' c' Gh' hcG hGa hsG).1
      ⟨y1 - y2, Submodule.sub_mem _ h1 h2, sub_ne_zero.2 ne, by rw [map_sub, e, sub_self]⟩
    exact step_trans hT hCaseI hExt hX4 hX5 hU1 hU2 hup hl H hf c hc norms_le_uniformBound hspan hG' hcG hGh' hGa htr

end Core
end AutomorphyLifting.Q.AffineGroupTranslations

namespace AutomorphyLifting.Q

theorem propB_of (h1b : JordanDecompositionUnipotents) (hS : SemisimpleElementsDense) (hCas : CasimirCoboundary) (hCl : PropCl) (hT : PropT)
    (hCaseI : PropCaseI) (hExt : PropExt) (hX4 : PropX4) (hX5 : PropX5) (hU0 : PropU0)
    (hU1 : PropU1) (hU2 : PropU2) (hBurnsideSubalgebraEqTop : BurnsideIrreducibleSpans) : StandardModuleFirstCohomologyVanishes := by
  intro n _
  by_contra hcon
  push Not at hcon
  choose l hp H hlt hf hirr c hc hnc using hcon
  have hl : Tendsto l (Filter.hyperfilter ℕ : Ultrafilter ℕ) atTop := by
    refine Filter.Tendsto.mono_left ?_ (Filter.hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun j => (hlt j).le) tendsto_id
  obtain ⟨K, _, π, hup, hac, hcz⟩ := hU0 l (Filter.hyperfilter ℕ) hl
  have hdiv : ∀ j, l j ∣ Nat.card (H j) := fun j => by
    by_contra hd
    have := hf j
    exact hnc j (AffineGroupTranslations.cob_avg (H j) (hc j) fun e => hd ((CharP.cast_eq_zero_iff (kl (l j)) (l j) _).1 e))
  have hx : ∀ j, ∃ x : H j, orderOf x = l j := fun j => by
    have := hf j
    exact exists_prime_orderOf_dvd_card' (l j) (hdiv j)
  choose x hx using hx
  exact AffineGroupTranslations.core_absurd hCas hT hCaseI hExt hX4 hX5 hU1 hU2 hBurnsideSubalgebraEqTop hup hl H hf hirr c hc hnc
    (fun j => (x j).1) (fun j => (x j).2) (fun j => by rw [Subgroup.orderOf_coe, hx])

end AutomorphyLifting.Q

end
end
