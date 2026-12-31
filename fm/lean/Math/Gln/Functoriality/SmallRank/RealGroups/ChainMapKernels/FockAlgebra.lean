import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
section
open Matrix Finset
open scoped Matrix.Norms.Operator Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange
variable {ι : Type} [Fintype ι] [LinearOrder ι]
abbrev io (i : ι) : RealExteriorMatrix ι := (eps ℝ i)ᵀ
abbrev ep (i : ι) : RealExteriorMatrix ι := eps ℝ i
abbrev sg : RealExteriorMatrix ι := exteriorParityMatrix ℝ
def par (X : RealExteriorMatrix ι) : RealExteriorMatrix ι := sg * X * sg
theorem sg_mul_self₄ : (sg : RealExteriorMatrix ι) * sg = 1 := sgn_sq
theorem sg_mul_ep_anticomm (i : ι) : (sg : RealExteriorMatrix ι) * ep i = -(ep i * sg) := sgn_eps i
theorem ep_mul_sg_anticomm (i : ι) : ep i * (sg : RealExteriorMatrix ι) = -(sg * ep i) := by rw [sg_mul_ep_anticomm, neg_neg]
theorem sg_transpose : (sg : RealExteriorMatrix ι)ᵀ = sg := diagonal_transpose _
theorem io_mul_sg_anticomm (i : ι) : io i * (sg : RealExteriorMatrix ι) = -(sg * io i) := by
  have := congrArg transpose (sg_mul_ep_anticomm i)
  simpa [transpose_mul, sg_transpose, ep, io] using this
theorem io_anticomm (i j : ι) : io i * io j + io j * io i = 0 := by
  have := congrArg transpose (eps_eps (R := ℝ) i j)
  simpa [transpose_mul, add_comm] using this
theorem ep_io_anticommutator (i j : ι) : ep i * io j + io j * ep i = if i = j then 1 else 0 := eps_iota i j
theorem par_ep_mul (i : ι) (X : RealExteriorMatrix ι) : par (ep i * X) = -(ep i * par X) := by
  simp only [par, ← mul_assoc, sg_mul_ep_anticomm, neg_mul]
theorem par_mul_ep (i : ι) (X : RealExteriorMatrix ι) : par (X * ep i) = -(par X * ep i) := by
  simp only [par, mul_assoc, ep_mul_sg_anticomm, mul_neg]
theorem par_mul_io (i : ι) (X : RealExteriorMatrix ι) : par (X * io i) = -(par X * io i) := by
  simp only [par, mul_assoc, io_mul_sg_anticomm, mul_neg]
theorem par_add (X Y : RealExteriorMatrix ι) : par (X + Y) = par X + par Y := by simp [par, mul_add, add_mul]
theorem par_smul (c : ℝ) (X : RealExteriorMatrix ι) : par (c • X) = c • par X := by simp [par]
theorem par_par (X : RealExteriorMatrix ι) : par (par X) = X := by
  simp only [par]; rw [show sg * (sg * X * sg) * sg = (sg * sg) * X * (sg * sg) by simp only [mul_assoc], sg_mul_self₄]; simp
def FockContractionOperator : Module.End ℝ (RealExteriorMatrix ι) where
  toFun X := ∑ j, ep j * par X * io j
  map_add' X Y := by simp [par_add, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [par_smul, Finset.smul_sum]
theorem fockContractionOperator_apply (X : RealExteriorMatrix ι) : FockContractionOperator X = ∑ j, ep j * par X * io j := rfl
theorem EE_ep_mul (i : ι) (X : RealExteriorMatrix ι) : FockContractionOperator (ep i * X) = ep i * FockContractionOperator X := by
  simp only [fockContractionOperator_apply, par_ep_mul, Finset.mul_sum, mul_neg, neg_mul, ← mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_neg_of_add_eq_zero_left (eps_eps (R := ℝ) j i)]; simp [ep]
theorem EE_mul_io (i : ι) (X : RealExteriorMatrix ι) : FockContractionOperator (X * io i) = FockContractionOperator X * io i := by
  simp only [fockContractionOperator_apply, par_mul_io, Finset.sum_mul, mul_neg, neg_mul, mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_neg_of_add_eq_zero_left (io_anticomm i j)]; simp
theorem EE_mul_ep (i : ι) (X : RealExteriorMatrix ι) : FockContractionOperator X * ep i = FockContractionOperator (X * ep i) + ep i * par X := by
  simp only [fockContractionOperator_apply, par_mul_ep, Finset.sum_mul, mul_neg, neg_mul, mul_assoc]
  have e : ∀ j, io j * ep i = (if i = j then 1 else 0) - ep i * io j := fun j => by
    rw [eq_sub_iff_add_eq, add_comm]; exact ep_io_anticommutator i j
  have e' : ∀ j, ep j * (par X * (io j * ep i)) = (if i = j then ep j * par X else 0) - ep j * (par X * (ep i * io j)) := fun j => by
    rw [e, mul_sub, mul_sub]; split_ifs <;> simp
  simp only [e', Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, mem_univ, if_true]
  abel
theorem par_sum {T : Type} (s : Finset T) (f : T → RealExteriorMatrix ι) : par (∑ j ∈ s, f j) = ∑ j ∈ s, par (f j) := by
  simp only [par, Finset.mul_sum, Finset.sum_mul]
theorem EE_par_comm (X : RealExteriorMatrix ι) : FockContractionOperator (par X) = par (FockContractionOperator X) := by
  simp only [fockContractionOperator_apply, par_sum, par_mul_io, par_ep_mul, par_par, neg_mul, neg_neg]
theorem fockContractionOperator_pow_ep_mul (k : ℕ) (i : ι) (X : RealExteriorMatrix ι) : (FockContractionOperator ^ k) (ep i * X) = ep i * (FockContractionOperator ^ k) X := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, EE_ep_mul, Module.End.mul_apply]
theorem fockContractionOperator_pow_mul_io (k : ℕ) (i : ι) (X : RealExteriorMatrix ι) : (FockContractionOperator ^ k) (X * io i) = (FockContractionOperator ^ k) X * io i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, EE_mul_io, Module.End.mul_apply]
theorem fockContractionOperator_pow_par (k : ℕ) (X : RealExteriorMatrix ι) : (FockContractionOperator ^ k) (par X) = par ((FockContractionOperator ^ k) X) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, EE_par_comm, Module.End.mul_apply]
theorem fockContractionOperator_pow_succ_mul_ep (k : ℕ) (i : ι) (X : RealExteriorMatrix ι) : (FockContractionOperator ^ (k + 1)) X * ep i =
    (FockContractionOperator ^ (k + 1)) (X * ep i) + ((k + 1 : ℕ) : ℝ) • (ep i * (FockContractionOperator ^ k) (par X)) := by
  induction k with
  | zero => simpa using EE_mul_ep i X
  | succ k ih =>
    have a : FockContractionOperator ((FockContractionOperator ^ k) (par X)) = (FockContractionOperator ^ (k + 1)) (par X) := by rw [pow_succ', Module.End.mul_apply]
    have b : par ((FockContractionOperator ^ (k + 1)) X) = (FockContractionOperator ^ (k + 1)) (par X) := (fockContractionOperator_pow_par _ _).symm
    simp only [pow_succ' FockContractionOperator (k + 1), Module.End.mul_apply]
    rw [EE_mul_ep, ih, map_add, map_smul, EE_ep_mul, a, b]
    push_cast; module
theorem par_row {Y : RealExteriorMatrix ι} {m : ℕ} (h : ∀ R : Finset ι, R.card < m → ∀ Q, Y R Q = 0) (R : Finset ι) (hR : R.card < m) (Q) :
    par Y R Q = 0 := by
  simp [par, sg, exteriorParityMatrix, diagonal_mul, mul_diagonal, h R hR]
theorem EE_apply_eq_zero_of_card_lt {Y : RealExteriorMatrix ι} {m : ℕ} (h : ∀ R : Finset ι, R.card < m → ∀ Q, Y R Q = 0) (P : Finset ι) (hP : P.card < m + 1) (Q) :
    FockContractionOperator Y P Q = 0 := by
  rw [fockContractionOperator_apply, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_assoc, mul_apply]
  refine Finset.sum_eq_zero fun R _ => ?_
  by_cases e : ep j P R = 0
  · simp [e]
  have c := eps_deg j P R e
  rw [mul_apply, Finset.sum_eq_zero fun T _ => by rw [par_row h R (by omega) T, zero_mul], mul_zero]
theorem fockContractionOperator_pow_entry_eq_zero (k : ℕ) (X : RealExteriorMatrix ι) (P : Finset ι) (hP : P.card < k) (Q) : (FockContractionOperator ^ k) X P Q = 0 := by
  induction k generalizing P Q with
  | zero => omega
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact EE_apply_eq_zero_of_card_lt (fun R hR Q => ih R hR Q) P hP Q
theorem EE_pow_card_succ_eq_zero : (FockContractionOperator ^ (Fintype.card ι + 1) : Module.End ℝ (RealExteriorMatrix ι)) = 0 := LinearMap.ext fun X => by
  ext P Q; exact fockContractionOperator_pow_entry_eq_zero _ X P (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ P)) Q
def eS (s : ℝ) : Module.End ℝ (RealExteriorMatrix ι) := ∑ k ∈ range (Fintype.card ι + 1), (s ^ k / k !) • FockContractionOperator ^ k
theorem sum_range_card_add_two_eq_eS (s : ℝ) : (∑ k ∈ range (Fintype.card ι + 2), (s ^ k / k !) • (FockContractionOperator ^ k : Module.End ℝ (RealExteriorMatrix ι))) = eS s := by
  rw [sum_range_succ, pow_succ, EE_pow_card_succ_eq_zero]; simp [eS]
theorem eS_apply_eq_sum (s : ℝ) (X : RealExteriorMatrix ι) : eS s X = ∑ k ∈ range (Fintype.card ι + 1), (s ^ k / k !) • (FockContractionOperator ^ k) X := by
  simp [eS, LinearMap.sum_apply]
theorem eS_apply_eq_sum_card_add_two (s : ℝ) (X : RealExteriorMatrix ι) : eS s X = ∑ k ∈ range (Fintype.card ι + 2), (s ^ k / k !) • (FockContractionOperator ^ k) X := by
  simp [← sum_range_card_add_two_eq_eS, LinearMap.sum_apply]
theorem eS_zero_apply (X : RealExteriorMatrix ι) : eS 0 X = X := by
  simp only [eS_apply_eq_sum, sum_range_succ']; simp
theorem eS_ep_mul (s : ℝ) (i : ι) (X : RealExteriorMatrix ι) : eS s (ep i * X) = ep i * eS s X := by
  simp only [eS_apply_eq_sum, fockContractionOperator_pow_ep_mul, Finset.mul_sum, mul_smul_comm]
theorem eS_mul_io (s : ℝ) (i : ι) (X : RealExteriorMatrix ι) : eS s (X * io i) = eS s X * io i := by
  simp only [eS_apply_eq_sum, fockContractionOperator_pow_mul_io, Finset.sum_mul, smul_mul_assoc]
theorem par_smul' (c : ℝ) (X : RealExteriorMatrix ι) : par (c • X) = c • par X := par_smul c X
theorem eS_par_comm (s : ℝ) (X : RealExteriorMatrix ι) : eS s (par X) = par (eS s X) := by
  simp only [eS_apply_eq_sum, fockContractionOperator_pow_par, par_sum, par_smul]
theorem eS_mul_ep (s : ℝ) (i : ι) (X : RealExteriorMatrix ι) : eS s X * ep i = eS s (X * ep i) + s • (ep i * eS s (par X)) := by
  have l : ∀ Y : RealExteriorMatrix ι, eS s Y = (∑ k ∈ range (Fintype.card ι + 1), (s ^ (k + 1) / (k + 1)!) • (FockContractionOperator ^ (k + 1)) Y) + Y := fun Y => by
    rw [eS_apply_eq_sum_card_add_two, sum_range_succ']; simp
  rw [l X, l (X * ep i), eS_apply_eq_sum s (par X), add_mul, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, fockContractionOperator_pow_succ_mul_ep, smul_add, mul_smul_comm, smul_smul, smul_smul]
  congr 2
  rw [Nat.factorial_succ]; push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Finset
open scoped Matrix.Norms.Operator Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def τ (t : ℝ) : RealExteriorMatrix ι := diagonal fun P => t ^ P.card
theorem τ_one : (τ 1 : RealExteriorMatrix ι) = 1 := by simp [τ]
theorem τ_zero : (τ 0 : RealExteriorMatrix ι) = pr 0 := by
  ext P Q; simp only [τ, pr, diagonal_apply]; split_ifs <;> simp_all [zero_pow_eq]
theorem tau_mul_ep (t : ℝ) (i : ι) : τ t * ep i = t • (ep i * τ t) := by
  ext P Q
  simp only [τ, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases e : ep i P Q = 0
  · simp [e]
  rw [eps_deg i P Q e, pow_succ]; ring
def dτ (t : ℝ) : RealExteriorMatrix ι := ∑ i, ep i * τ t * io i
theorem dτ_eq (t : ℝ) : (dτ t : RealExteriorMatrix ι) = diagonal fun P => (P.card : ℝ) * t ^ (P.card - 1) := by
  have e : ∀ i : ι, ep i * τ t = (diagonal fun P : Finset ι => t ^ (P.card - 1)) * ep i := fun i => by
    ext P Q
    simp only [τ, diagonal_mul, mul_diagonal]
    by_cases e : ep i P Q = 0
    · simp [e]
    rw [eps_deg i P Q e]; simp [mul_comm]
  have o : ∑ i : ι, ep i * io i = diagonal fun P : Finset ι => (P.card : ℝ) := by
    rw [← dLam_one, dLam]; simp [one_apply]
  simp only [dτ, e, mul_assoc, ← Finset.mul_sum, o, diagonal_mul_diagonal]
  congr 1; ext P; ring
theorem hasDerivAt_tau (t : ℝ) : HasDerivAt (τ : ℝ → RealExteriorMatrix ι) (dτ t) t := by
  refine hasDerivAt_matrix_of_entries fun P Q => ?_
  rw [dτ_eq]
  by_cases e : P = Q
  · subst e; simpa [τ] using hasDerivAt_pow P.card t
  · simpa [τ, diagonal_apply_ne _ e] using hasDerivAt_const t (0 : ℝ)
theorem sg_comm_of_degree_zero {m : RealExteriorMatrix ι} (h : ∀ P Q : Finset ι, P.card ≠ Q.card → m P Q = 0) : sg * m = m * sg := by
  ext P Q
  simp only [sg, exteriorParityMatrix, diagonal_mul, mul_diagonal]
  by_cases e : P.card = Q.card
  · rw [e]; ring
  · simp [h P Q e]
theorem par_deg {m : RealExteriorMatrix ι} (h : ∀ P Q : Finset ι, P.card ≠ Q.card → m P Q = 0) : par m = m := by
  rw [par, sg_comm_of_degree_zero h, mul_assoc, sg_mul_self₄, mul_one]
theorem deg_mul {a b : RealExteriorMatrix ι} (h : ∀ P Q : Finset ι, P.card ≠ Q.card → a P Q = 0) (h' : ∀ P Q : Finset ι, P.card ≠ Q.card → b P Q = 0)
    (P Q : Finset ι) (e : P.card ≠ Q.card) : (a * b) P Q = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun R _ => ?_
  by_cases c : P.card = R.card
  · rw [h' R Q (c ▸ e), mul_zero]
  · rw [h P R c, zero_mul]
theorem τ_deg (t : ℝ) (P Q : Finset ι) (e : P.card ≠ Q.card) : (τ t : RealExteriorMatrix ι) P Q = 0 :=
  diagonal_apply_ne _ fun c => e (c ▸ rfl)
theorem hasDerivAt_eS_one_sub {Z : ℝ → RealExteriorMatrix ι} {Z' : RealExteriorMatrix ι} {t : ℝ} (h : HasDerivAt Z Z' t) :
    HasDerivAt (fun t => eS (1 - t) (Z t)) (-FockContractionOperator (eS (1 - t) (Z t)) + eS (1 - t) Z') t := by
  have e : ∀ t, eS (1 - t) (Z t) = ∑ k ∈ range (Fintype.card ι + 2), ((1 - t) ^ k / k !) • (FockContractionOperator ^ k) (Z t) := fun t => eS_apply_eq_sum_card_add_two _ _
  have hk : ∀ k, HasDerivAt (fun t => (FockContractionOperator ^ k : Module.End ℝ (RealExteriorMatrix ι)) (Z t)) ((FockContractionOperator ^ k) Z') t := fun k =>
    (LinearMap.toContinuousLinearMap (FockContractionOperator ^ k : Module.End ℝ (RealExteriorMatrix ι))).hasFDerivAt.comp_hasDerivAt t h
  have c : ∀ k : ℕ, HasDerivAt (fun t : ℝ => (1 - t) ^ k / (k ! : ℝ)) (-(k * (1 - t) ^ (k - 1)) / (k ! : ℝ)) t := fun k => by
    have := (((hasDerivAt_id t).const_sub 1).pow k).div_const (k ! : ℝ)
    simpa using this
  have d := HasDerivAt.fun_sum (u := range (Fintype.card ι + 2)) fun k _ => (c k).smul (hk k)
  rw [show (fun t => eS (1 - t) (Z t)) = _ from funext e]
  refine d.congr_deriv ?_
  rw [Finset.sum_add_distrib, add_comm, eS_apply_eq_sum_card_add_two _ Z']
  congr 1
  rw [sum_range_succ', eS_apply_eq_sum (1 - t), map_sum, ← Finset.sum_neg_distrib]
  simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, zero_smul, add_zero, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Module.End.mul_apply, ← pow_succ', ← neg_smul]
  congr 1
  rw [Nat.factorial_succ]; push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
theorem EE_pr_eq_smul_pr_succ (p : ℕ) : FockContractionOperator (pr p : RealExteriorMatrix ι) = ((p + 1 : ℕ) : ℝ) • pr (p + 1) := by
  have e : par (pr p : RealExteriorMatrix ι) = pr p := par_deg fun P Q e => diagonal_apply_ne _ fun c => e (c ▸ rfl)
  have o : ∑ i : ι, ep i * io i = diagonal fun P : Finset ι => (P.card : ℝ) := by
    rw [← dLam_one, dLam]; simp [one_apply]
  have t : FockContractionOperator (pr p : RealExteriorMatrix ι) = pr (p + 1) * ∑ i : ι, ep i * io i := by
    simp only [fockContractionOperator_apply, e, ← pr_succ_mul_eps, mul_assoc, Finset.mul_sum]
  rw [t, o, pr, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1; ext P; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs with c <;> simp [c]
theorem fockContractionOperator_pow_pr_zero (k : ℕ) : (FockContractionOperator ^ k) (pr 0 : RealExteriorMatrix ι) = (k ! : ℝ) • pr k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, EE_pr_eq_smul_pr_succ, smul_smul, Nat.factorial_succ]; push_cast; ring_nf
theorem eS_one_pr_zero : eS 1 (pr 0 : RealExteriorMatrix ι) = 1 := by
  simp only [eS_apply_eq_sum, fockContractionOperator_pow_pr_zero, smul_smul]
  have : ∀ k : ℕ, (1 : ℝ) ^ k / (k ! : ℝ) * (k ! : ℝ) = 1 := fun k => by
    have : (k ! : ℝ) ≠ 0 := by positivity
    field_simp; simp
  simp only [this, one_smul]
  ext P Q
  rw [Matrix.sum_apply]
  by_cases e : P = Q
  · subst e
    simp only [pr, diagonal_apply_eq, one_apply_eq]
    rw [Finset.sum_ite_eq]
    simp only [mem_range, ite_eq_left_iff]
    exact fun h => (h (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ P))).elim
  · simp [pr, diagonal_apply_ne _ e, one_apply_ne e]
theorem dLam_commutator_io (a : Matrix ι ι ℝ) (j : ι) : dLam a * io j - io j * dLam a = -∑ i, a j i • io i := by
  have := congrArg transpose (dLam_eps aᵀ j)
  rw [transpose_sub, transpose_mul, transpose_mul, dLam_transpose, transpose_transpose] at this
  rw [← neg_sub, this, transpose_sum]
  simp [transpose_smul, io]
theorem par_cl {n : RealExteriorMatrix ι} (h : sg * n = n * sg) (X : RealExteriorMatrix ι) : par (n * X) = n * par X := by
  simp only [par, ← mul_assoc, h]
theorem par_mul_of_sg_comm {n : RealExteriorMatrix ι} (h : sg * n = n * sg) (X : RealExteriorMatrix ι) : par (X * n) = par X * n := by
  simp only [par, mul_assoc, h]
theorem par_sub (X Y : RealExteriorMatrix ι) : par (X - Y) = par X - par Y := by simp [par, mul_sub, sub_mul]
theorem EE_commutator_dLam (a : Matrix ι ι ℝ) (X : RealExteriorMatrix ι) : FockContractionOperator (dLam a * X - X * dLam a) = dLam a * FockContractionOperator X - FockContractionOperator X * dLam a := by
  have hn : sg * dLam a = dLam a * sg := sg_comm_of_degree_zero (dLam_deg a)
  have e1 : ∀ j, dLam a * ep j = ep j * dLam a + ∑ i, a i j • ep i := fun j => by
    rw [← dLam_eps a j]; abel
  have e2 : ∀ j, io j * dLam a = dLam a * io j + ∑ i, a j i • io i := fun j => by
    have := dLam_commutator_io a j
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  have t : ∀ j, dLam a * (ep j * par X * io j) - ep j * par X * io j * dLam a = ep j * (dLam a * par X - par X * dLam a) * io j +
      (∑ i, a i j • (ep i * par X * io j) - ∑ i, a j i • (ep j * par X * io i)) := fun j => by
    rw [show dLam a * (ep j * par X * io j) = (dLam a * ep j) * par X * io j by simp only [mul_assoc], e1,
      show ep j * par X * io j * dLam a = ep j * par X * (io j * dLam a) by simp only [mul_assoc], e2]
    simp only [add_mul, mul_add, mul_sub, sub_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  rw [fockContractionOperator_apply, fockContractionOperator_apply, par_sub, par_cl hn, par_mul_of_sg_comm hn, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j _ => t j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun j i => a i j • (ep i * par X * io j))]
  simp
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Finset
open scoped Matrix.Norms.Operator Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange
variable {ι : Type} [Fintype ι] [LinearOrder ι]
theorem fockContractionOperator_pow_commutator_dLam (a : Matrix ι ι ℝ) (k : ℕ) (X : RealExteriorMatrix ι) :
    (FockContractionOperator ^ k) (dLam a * X - X * dLam a) = dLam a * (FockContractionOperator ^ k) X - (FockContractionOperator ^ k) X * dLam a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, EE_commutator_dLam, Module.End.mul_apply]
theorem eS_commutator_dLam (a : Matrix ι ι ℝ) (s : ℝ) (X : RealExteriorMatrix ι) :
    eS s (dLam a * X - X * dLam a) = dLam a * eS s X - eS s X * dLam a := by
  simp only [eS_apply_eq_sum, fockContractionOperator_pow_commutator_dLam, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, smul_sub, mul_smul_comm, smul_mul_assoc]
section orth
variable {u : Matrix ι ι ℝ} (hu : uᵀ * u = 1)
include hu
theorem transpose_Lam_mul_Lam : (Lam u)ᵀ * Lam u = 1 := by rw [← Lam_transpose, ← Lam_mul, hu, Lam_one]
theorem Lam_LT : Lam u * (Lam u)ᵀ = 1 := mul_eq_one_comm.1 (transpose_Lam_mul_Lam hu)
theorem u_T : uᵀᵀ * uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.1 hu
theorem ep_mul_Lam (j : ι) : ep j * Lam u = Lam u * ∑ i, u j i • ep i := by
  have := congrArg (fun m => Lam u * m * Lam u) (Lam_eps uᵀ j)
  simp only [Lam_transpose, transpose_apply] at this
  rw [← mul_assoc (Lam u) (Lam u)ᵀ, Lam_LT hu, one_mul, ← mul_assoc (Lam u) _ (Lam u)ᵀ, mul_assoc _ (Lam u)ᵀ (Lam u), transpose_Lam_mul_Lam hu, mul_one] at this
  exact this
theorem transpose_Lam_mul_io (j : ι) : (Lam u)ᵀ * io j = (∑ i, u j i • io i) * (Lam u)ᵀ := by
  have := congrArg transpose (ep_mul_Lam hu j)
  rw [transpose_mul, transpose_mul, transpose_sum] at this
  simpa [transpose_smul, io] using this
theorem par_conj (X : RealExteriorMatrix ι) : par (Lam u * X * (Lam u)ᵀ) = Lam u * par X * (Lam u)ᵀ := by
  have h1 : sg * Lam u = Lam u * sg := sg_comm_of_degree_zero (Lam_deg u)
  have h2 : sg * (Lam u)ᵀ = (Lam u)ᵀ * sg := by rw [← Lam_transpose]; exact sg_comm_of_degree_zero (Lam_deg uᵀ)
  rw [par_mul_of_sg_comm h2, par_cl h1]
theorem EE_conj_Lam (X : RealExteriorMatrix ι) : FockContractionOperator (Lam u * X * (Lam u)ᵀ) = Lam u * FockContractionOperator X * (Lam u)ᵀ := by
  have t : ∀ j, ep j * (Lam u * par X * (Lam u)ᵀ) * io j =
      Lam u * (∑ i, ∑ l, (u j i * u j l) • (ep i * par X * io l)) * (Lam u)ᵀ := fun j => by
    rw [← mul_assoc, ← mul_assoc, ep_mul_Lam hu, mul_assoc _ _ (io j), transpose_Lam_mul_io hu, mul_assoc _ (par X), mul_assoc (Lam u), mul_assoc (Lam u),
      ← mul_assoc _ _ (Lam u)ᵀ, ← mul_assoc _ _ (Lam u)ᵀ]
    congr 2
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [fockContractionOperator_apply, par_conj hu, Finset.sum_congr rfl fun j _ => t j, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  rw [fockContractionOperator_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have o : ∀ l, ∑ j, u j i * u j l = if i = l then 1 else 0 := fun l => by
    have := congrFun (congrFun hu i) l
    simpa [mul_apply, one_apply] using this
  simp [← Finset.sum_smul, o]
theorem fockContractionOperator_pow_conj_Lam (k : ℕ) (X : RealExteriorMatrix ι) : (FockContractionOperator ^ k) (Lam u * X * (Lam u)ᵀ) = Lam u * (FockContractionOperator ^ k) X * (Lam u)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, EE_conj_Lam hu, Module.End.mul_apply]
theorem eS_conj_Lam (s : ℝ) (X : RealExteriorMatrix ι) : eS s (Lam u * X * (Lam u)ᵀ) = Lam u * eS s X * (Lam u)ᵀ := by
  simp only [eS_apply_eq_sum, fockContractionOperator_pow_conj_Lam hu, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
end orth
def ioL : (ι → ℝ) →ₗ[ℝ] RealExteriorMatrix ι where
  toFun w := ∑ i, w i • io i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]
theorem ioL_apply₂ (w : ι → ℝ) : ioL w = ∑ i, w i • io i := rfl
theorem ioL_single (i : ι) : ioL (Pi.single i 1 : ι → ℝ) = io i := by
  simp [ioL_apply₂, Pi.single_apply]
theorem ioL_anticommutator_ep (w : ι → ℝ) (i : ι) : ioL w * ep i + ep i * ioL w = w i • 1 := by
  simp only [ioL_apply₂, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add]
  have : ∀ j, io j * ep i + ep i * io j = if i = j then 1 else 0 := fun j => by rw [add_comm]; exact ep_io_anticommutator i j
  simp [this]
theorem ioL_commutator_dLam_transpose (a : Matrix ι ι ℝ) (w : ι → ℝ) : ioL w * dLam aᵀ - dLam aᵀ * ioL w = ioL (a *ᵥ w) := by
  have e : ∀ j, io j * dLam aᵀ - dLam aᵀ * io j = ∑ i, a i j • io i := fun j => by
    rw [← neg_sub, dLam_commutator_io, neg_neg]; simp
  simp only [ioL_apply₂, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, e]
  simp only [Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
theorem Lam_conj_ioL {u : Matrix ι ι ℝ} (hu : uᵀ * u = 1) (w : ι → ℝ) : Lam u * ioL w * (Lam u)ᵀ = ioL (u *ᵥ w) := by
  have e : ∀ j, Lam u * io j * (Lam u)ᵀ = ∑ i, u i j • io i := fun j => by
    have := transpose_Lam_mul_io (u_T hu) j
    rw [← Lam_transpose, transpose_transpose] at this
    rw [this, mul_assoc, Lam_LT hu, mul_one]
    simp only [transpose_apply]
  simp only [ioL_apply₂, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, e]
  simp only [Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Finset
open scoped Matrix.Norms.Operator Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def rk (j : ι) : ℕ := (univ.filter (· < j)).card
def cS (S : Finset ι) : ℝ := ∏ j ∈ S, (-1) ^ rk j
theorem cS_sq (S : Finset ι) : cS S * cS S = 1 := by
  simp only [cS, ← Finset.prod_mul_distrib, ← pow_add, ← two_mul, pow_mul]; simp
def SignedHodgeStar : RealExteriorMatrix ι := of fun P Q => if P = Qᶜ then cS Q else 0
theorem Cm_mul (m : RealExteriorMatrix ι) (P Q) : ((SignedHodgeStar : RealExteriorMatrix ι) * m) P Q = cS Pᶜ * m Pᶜ Q := by
  rw [mul_apply, Finset.sum_eq_single Pᶜ]
  · simp [SignedHodgeStar]
  · intro R _ e
    have : P ≠ Rᶜ := fun c => e (by rw [c, compl_compl])
    simp [SignedHodgeStar, this]
  · simp
theorem mul_signedHodgeStar_transpose_apply (m : RealExteriorMatrix ι) (P Q) : (m * (SignedHodgeStar : RealExteriorMatrix ι)ᵀ) P Q = m P Qᶜ * cS Qᶜ := by
  rw [mul_apply, Finset.sum_eq_single Qᶜ]
  · simp [SignedHodgeStar]
  · intro R _ e
    have : Q ≠ Rᶜ := fun c => e (by rw [c, compl_compl])
    simp [SignedHodgeStar, this]
  · simp
theorem signedHodgeStar_mul_transpose : (SignedHodgeStar : RealExteriorMatrix ι) * SignedHodgeStarᵀ = 1 := by
  ext P Q
  rw [Cm_mul, transpose_apply, SignedHodgeStar, of_apply, one_apply]
  by_cases e : P = Q
  · subst e; simp [cS_sq]
  · have e' : Q ≠ P := fun c => e c.symm
    simp [e, e']
theorem transpose_mul_signedHodgeStar : (SignedHodgeStar : RealExteriorMatrix ι)ᵀ * SignedHodgeStar = 1 := mul_eq_one_comm.1 signedHodgeStar_mul_transpose
theorem cS_insert {R : Finset ι} {j : ι} (h : j ∉ R) : cS (insert j R) = (-1) ^ rk j * cS R := by
  simp [cS, Finset.prod_insert h]
theorem rk_split (R : Finset ι) (j : ι) (h : j ∉ R) :
    (R.filter (· < j)).card + ((insert j R)ᶜ.filter (· < j)).card = rk j := by
  rw [rk, ← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_union, mem_filter, mem_compl, mem_insert, mem_univ, true_and]
    constructor
    · rintro (⟨_, b⟩ | ⟨_, b⟩) <;> exact b
    · intro b
      by_cases c : a ∈ R
      · exact Or.inl ⟨c, b⟩
      · exact Or.inr ⟨fun d => d.elim (fun e => (e ▸ b).false.elim) c, b⟩
  · refine Finset.disjoint_left.2 fun a ha hb => ?_
    simp only [mem_filter, mem_compl, mem_insert, not_or] at ha hb
    exact hb.1.2 ha.1
theorem eps_ne {P Q : Finset ι} {j : ι} : eps ℝ j P Q ≠ 0 ↔ j ∉ Q ∧ P = insert j Q := by
  simp only [eps, of_apply]
  split_ifs with c
  · simp [c]
  · simpa using c
theorem signedHodgeStar_mul_io (j : ι) : (SignedHodgeStar : RealExteriorMatrix ι) * io j = ep j * SignedHodgeStar := by
  ext P Q
  rw [Cm_mul, mul_apply, Finset.sum_eq_single Qᶜ]
  · show cS Pᶜ * eps ℝ j Q Pᶜ = eps ℝ j P Qᶜ * SignedHodgeStar Qᶜ Q
    by_cases c : j ∉ Pᶜ ∧ Q = insert j Pᶜ
    · obtain ⟨h, rfl⟩ := c
      have e2 : j ∉ (insert j Pᶜ)ᶜ := by simp
      have e3 : P = insert j (insert j Pᶜ)ᶜ := by
        ext a; simp only [mem_insert, mem_compl, not_or]
        by_cases b : a = j
        · subst b; simpa using h
        · simp [b]
      have e1 : cS (insert j Pᶜ) = (-1) ^ rk j * cS Pᶜ := cS_insert h
      simp only [SignedHodgeStar, of_apply, if_true, e1, eps]
      rw [if_pos ⟨h, trivial⟩, if_pos ⟨e2, e3⟩, ← rk_split _ _ h, pow_add]
      have s : ∀ n : ℕ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
      linear_combination (-(cS Pᶜ) * (-1) ^ (Pᶜ.filter (· < j)).card) * s ((insert j Pᶜ)ᶜ.filter (· < j)).card
    · have e : eps ℝ j Q Pᶜ = 0 := by by_contra d; exact c (eps_ne.1 d)
      have e' : eps ℝ j P Qᶜ = 0 := by
        by_contra d
        obtain ⟨a, b⟩ := eps_ne.1 d
        refine c ⟨by rw [b]; simp, ?_⟩
        rw [b]; ext x; simp only [mem_insert, mem_compl, not_or]
        by_cases y : x = j
        · subst y; simpa using a
        · simp [y]
      simp [e, e', ep]
  · intro R _ e
    have : R ≠ Qᶜ := e
    have : R = Qᶜ ↔ False := by simpa using e
    simp [SignedHodgeStar, this]
  · simp
def rev (m : RealExteriorMatrix ι) : RealExteriorMatrix ι := SignedHodgeStar * mᵀ * SignedHodgeStarᵀ
theorem rev_ap (m : RealExteriorMatrix ι) (P Q) : rev m P Q = cS Pᶜ * m Qᶜ Pᶜ * cS Qᶜ := by
  rw [rev, mul_signedHodgeStar_transpose_apply, Cm_mul, transpose_apply]
theorem rev_one : rev (1 : RealExteriorMatrix ι) = 1 := by simp [rev, signedHodgeStar_mul_transpose]
theorem rev_mul (a b : RealExteriorMatrix ι) : rev (a * b) = rev b * rev a := by
  simp only [rev, transpose_mul]
  rw [show SignedHodgeStar * bᵀ * SignedHodgeStarᵀ * (SignedHodgeStar * aᵀ * SignedHodgeStarᵀ) = SignedHodgeStar * bᵀ * (SignedHodgeStarᵀ * SignedHodgeStar) * aᵀ * SignedHodgeStarᵀ by simp only [mul_assoc], transpose_mul_signedHodgeStar]
  simp only [mul_one, mul_assoc]
theorem rev_add (a b : RealExteriorMatrix ι) : rev (a + b) = rev a + rev b := by simp [rev, mul_add, add_mul]
theorem rev_smul (c : ℝ) (a : RealExteriorMatrix ι) : rev (c • a) = c • rev a := by simp [rev]
theorem rev_wedgeOperator (j : ι) : rev (ep j) = ep j := by
  rw [rev, show (ep j)ᵀ = io j from rfl, signedHodgeStar_mul_io, mul_assoc, signedHodgeStar_mul_transpose, mul_one]
theorem rev_deg {m : RealExteriorMatrix ι} (h : ∀ P Q : Finset ι, P.card ≠ Q.card → m P Q = 0) (P Q : Finset ι) (e : P.card ≠ Q.card) : rev m P Q = 0 := by
  rw [rev_ap, h Qᶜ Pᶜ, mul_zero, zero_mul]
  simp only [card_compl]
  have := card_le_univ P; have := card_le_univ Q
  omega
theorem rev_lam {u : Matrix ι ι ℝ} (hu : uᵀ * u = 1) (hd : u.det = 1) : rev (Lam u) = (Lam u)ᵀ := by
  have hu' : u * uᵀ = 1 := mul_eq_one_comm.1 hu
  have r : ∀ j, ep j * rev (Lam u) = rev (Lam u) * ∑ i, u i j • ep i := fun j => by
    have := congrArg rev (Lam_eps u j)
    rw [rev_mul, rev_mul, rev_wedgeOperator] at this
    have s : rev (∑ i, u i j • eps ℝ i) = ∑ i, u i j • ep i := by
      have : ∀ (T : Finset ι) (f : ι → RealExteriorMatrix ι), rev (∑ i ∈ T, f i) = ∑ i ∈ T, rev (f i) := fun T f => by
        simp only [rev, transpose_sum, Finset.mul_sum, Finset.sum_mul]
      rw [this]; exact Finset.sum_congr rfl fun i _ => by rw [rev_smul, rev_wedgeOperator]
    rw [s] at this; exact this
  refine ext_eps _ _ (fun l => ∑ j, u l j • ep j) (fun l => ?_) (fun l => ?_) fun P => ?_
  · simp only [Finset.sum_mul, smul_mul_assoc]
    simp only [show ∀ j, eps ℝ j * rev (Lam u) = _ from r, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have o : ∀ i, ∑ j, u l j * u i j = if l = i then 1 else 0 := fun i => by
      have := congrFun (congrFun hu' l) i
      simpa [mul_apply, one_apply] using this
    simp [← Finset.sum_smul, o]
  · have := Lam_eps uᵀ l
    simpa [Lam_transpose] using this
  · rw [rev_ap, transpose_apply, compl_empty]
    by_cases e : P = ∅
    · subst e; simp [Lam_univ, hd, Lam_empty, cS_sq]
    · have hc := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 e)
      have hl := card_le_univ P
      have z1 : Lam u univ Pᶜ = 0 := Lam_deg u _ _ (by simp only [card_compl, card_univ]; omega)
      have z2 : Lam u ∅ P = 0 := Lam_deg u _ _ (by simp only [card_empty]; omega)
      simp [z1, z2]
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ}
variable (S) in
structure Aff : Prop where
  lin : ∃ L : G → (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ x w, S.act (S.r x) w = S.pt x + L x w
  sec : ∃ σ : (ι → ℝ) → G, ContinuousOn σ S.U ∧ ∀ w ∈ S.U, S.pt (σ w) = w
  cvx : ∀ w ∈ S.U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • w ∈ S.U
theorem Aff.D_pt (h : Aff S) : (∀ x y, S.D (x * y) = S.D x * S.D y) ∧ ∀ x y, S.pt (x * y) = S.pt x + S.D x *ᵥ S.pt y := by
  obtain ⟨L, hL⟩ := h.lin
  have J : ∀ x y, S.ActionJacobianMatrix x y = LinearMap.toMatrix' (L x) := fun x y => by
    have d : HasFDerivAt (S.act (S.r x)) (LinearMap.toContinuousLinearMap (L x)) y := by
      rw [show S.act (S.r x) = fun w => S.pt x + L x w from funext (hL x)]
      exact (LinearMap.toContinuousLinearMap (L x)).hasFDerivAt.const_add _
    rw [Sym.ActionJacobianMatrix, d.fderiv]; rfl
  have e : ∀ x, S.D x = LinearMap.toMatrix' (L x) := fun x => by
    simpa [S.D_one, J] using S.D_mul x 1
  refine ⟨fun x y => by rw [S.D_mul, J, ← e], fun x y => ?_⟩
  rw [S.pt_mul, hL, e, LinearMap.toMatrix'_mulVec]
theorem Aff.D_m (h : Aff S) (x y) : S.D (x * y) = S.D x * S.D y := h.D_pt.1 x y
theorem Aff.pt_m (h : Aff S) (x y) : S.pt (x * y) = S.pt x + S.D x *ᵥ S.pt y := h.D_pt.2 x y
theorem N_one : S.N 1 = 1 := by simp [Sym.N, S.D_one, Lam_one]
theorem Aff.N_m (h : Aff S) (x y) : S.N (x * y) = S.N y * S.N x := by
  simp only [Sym.N, h.D_m, transpose_mul, Lam_mul]
theorem Aff.Ni_mul (h : Aff S) (x y) : S.InverseExteriorFrameMatrix (x * y) = S.InverseExteriorFrameMatrix x * S.InverseExteriorFrameMatrix y := by
  simp only [Sym.InverseExteriorFrameMatrix, h.D_m, transpose_mul, Matrix.mul_inv_rev, Lam_mul]
theorem auxMatrixFunction_one : S.InverseExteriorFrameMatrix 1 = 1 := by simp [Sym.InverseExteriorFrameMatrix, S.D_one, Lam_one]
variable (S) in
def AA (j : ι) : Matrix ι ι ℝ := rightLieDerivative₂ S.toLG (S.Y j) S.D 1
variable (S) in
def nn (j : ι) : RealExteriorMatrix ι := dLam (AA S j)ᵀ
variable (S) in
def xi (j : ι) (v : ι → ℝ) : ι → ℝ := Pi.single j 1 + AA S j *ᵥ v
theorem dR_N_one_eq_nn (j : ι) : rightLieDerivative₂ S.toLG (S.Y j) S.N 1 = nn S j := by
  rw [S.dR_N_eq_dLam_mul, N_one, mul_one, nn, Sym.C, S.D_one, inv_one, one_mul, AA]
theorem sum_nn : ∑ j, ep j * nn S j = 0 := by
  have := S.sum_eps_N 1
  simpa [dR_N_one_eq_nn] using this
theorem N_mul_ep (x : G) (i : ι) : S.N x * ep i = ∑ a, S.D x i a • (ep a * S.N x) := by
  have := Lam_eps (S.D x)ᵀ i
  simp only [Finset.sum_mul, smul_mul_assoc, transpose_apply] at this
  exact this
theorem hasDerivAt_mulVec_const {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {t : ℝ} (h : HasDerivAt f f' t) (v : ι → ℝ) :
    HasDerivAt (fun t => f t *ᵥ v) (f' *ᵥ v) t := hasDerivAt_pi.2 fun i => by
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_ent h i j).mul_const (v j)
theorem dR_pt_one_eq_single (j : ι) : rightLieDerivative₂ S.toLG (S.Y j) S.pt 1 = Pi.single j 1 := by
  funext i
  have := congrFun (congrFun (S.D_one) i) j
  simp only [Sym.D, of_apply, one_apply] at this
  simp [this, Pi.single_apply]
theorem Aff.dL_pt_eq_xi (h : Aff S) (j : ι) (y : G) : dL S.toLG (S.Y j) S.pt y = xi S j (S.pt y) := by
  have a := S.smooth_pt₂.hR (S.Y j) 1
  have b := hasDerivAt_mulVec_const (S.smooth_D.hR (S.Y j) 1) (S.pt y)
  have c := (a.fun_add b).deriv
  simp only [one_mul] at c
  simp only [dL, h.pt_m]
  rw [xi, AA, ← dR_pt_one_eq_single (S := S) j]
  exact c
theorem Aff.dL_N_eq_mul_nn (h : Aff S) (j : ι) (y : G) : dL S.toLG (S.Y j) S.N y = S.N y * nn S j := by
  have c := ((S.smooth_N.hR (S.Y j) 1).const_mul (S.N y)).deriv
  simp only [one_mul] at c
  simp only [dL, h.N_m, ← dR_N_one_eq_nn (S := S) j]
  exact c
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] {L : LG G A} (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {H : G → V}
theorem ex_ev (Z : L.g) {N : Set G} (hN : N ∈ 𝓝 (1 : G)) : ∀ᶠ t : ℝ in 𝓝 0, L.ex Z t ∈ N := by
  have c : ContinuousAt (fun t : ℝ => L.ex Z t) 0 := by
    rw [L.emb.continuousAt_iff]
    exact ((cR Z 1).continuousAt).congr (.of_forall fun t => by simp)
  exact c (by simpa [L.ex_zero] using hN)
theorem cut {C : Set G} (h : IsCompact C) : ∃ B : G → V →L[ℝ] V, Continuous B ∧ HasCompactSupport B ∧ ∀ z ∈ C, B z = ContinuousLinearMap.id ℝ V := by
  obtain ⟨f, a, -, c, -⟩ := exists_continuous_one_zero_of_isCompact h isClosed_empty (by simp)
  refine ⟨fun z => f z • ContinuousLinearMap.id ℝ V, by fun_prop, c.smul_right, fun z hz => ?_⟩
  simp [a hz]
theorem integral_dR_eq_zero (h : IsLocallySmoothRestriction L H) (c : HasCompactSupport H) (Z : L.g) : ∫ y, rightLieDerivative₂ L Z H y ∂μ = 0 := by
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨B, b1, b2, b3⟩ := cut (V := V) (c.isCompact.mul cN.inv)
  have a := h.par_R μ b1 b2 (g := id) (g' := fun _ => 1) continuous_id continuous_const Z 1
  have e1 : ∀ x ∈ N, ∫ z, B z (H (id z * x * 1)) ∂μ = ∫ z, H z ∂μ := fun x hx => by
    rw [← integral_mul_right_eq_self H x]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases s : H (z * x) = 0
    · simp [s]
    have : z ∈ tsupport H * N⁻¹ := ⟨z * x, subset_tsupport _ s, x⁻¹, by simpa using hx, by simp⟩
    simp [b3 z this]
  have e2 : ∀ z, B z (rightLieDerivative₂ L Z (fun x => H (id z * x * 1)) 1) = rightLieDerivative₂ L Z H z := fun z => by
    by_cases s : z ∈ tsupport H
    · have : z ∈ tsupport H * N⁻¹ := ⟨z, s, 1, by simpa using mem_of_mem_nhds hN, by simp⟩
      simp [b3 z this, rightLieDerivative₂]
    · have : rightLieDerivative₂ L Z H z = 0 := dR_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 s) Z
      have e3 : rightLieDerivative₂ L Z (fun x => H (id z * x * 1)) 1 = rightLieDerivative₂ L Z H z := by simp [rightLieDerivative₂]
      rw [e3, this, map_zero]
  simp only [e2] at a
  rw [← a, rightLieDerivative₂]
  refine Filter.EventuallyEq.deriv_eq ?_ |>.trans (deriv_const _ (∫ z, H z ∂μ))
  filter_upwards [ex_ev Z hN] with t ht
  simpa using e1 _ ht
theorem integral_dL_eq_zero (h : IsLocallySmoothRestriction L H) (c : HasCompactSupport H) (Z : L.g) : ∫ y, dL L Z H y ∂μ = 0 := by
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨B, b1, b2, b3⟩ := cut (V := V) (cN.inv.mul c.isCompact)
  have a := h.par_L μ b1 b2 (g := fun _ => 1) (g' := id) continuous_const continuous_id Z 1
  have e1 : ∀ x ∈ N, ∫ z, B z (H (1 * x * id z)) ∂μ = ∫ z, H z ∂μ := fun x hx => by
    rw [← integral_mul_left_eq_self H x]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases s : H (x * z) = 0
    · simp [s]
    have : z ∈ N⁻¹ * tsupport H := ⟨x⁻¹, by simpa using hx, x * z, subset_tsupport _ s, by simp⟩
    simp [b3 z this]
  have e2 : ∀ z, B z (dL L Z (fun x => H (1 * x * id z)) 1) = dL L Z H z := fun z => by
    by_cases s : z ∈ tsupport H
    · have : z ∈ N⁻¹ * tsupport H := ⟨1, by simpa using mem_of_mem_nhds hN, z, s, by simp⟩
      simp [b3 z this, dL]
    · have : dL L Z H z = 0 := dL_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 s) Z
      have e3 : dL L Z (fun x => H (1 * x * id z)) 1 = dL L Z H z := by simp [dL]
      rw [e3, this, map_zero]
  simp only [e2] at a
  rw [← a, dL]
  refine Filter.EventuallyEq.deriv_eq ?_ |>.trans (deriv_const _ (∫ z, H z ∂μ))
  filter_upwards [ex_ev Z hN] with t ht
  simpa using e1 _ ht
section act
variable [FiniteDimensional ℝ V] (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V))
def lC : RealExteriorMatrix ι →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap l.toLinearMap
theorem lC_apply (m : RealExteriorMatrix ι) : lC l m = l m := rfl
variable {F : G → RealExteriorMatrix ι} {ψ : G → V}
theorem smooth_bilinear_apply (hF : IsLocallySmoothRestriction L F) (hψ : IsLocallySmoothRestriction L ψ) : IsLocallySmoothRestriction L fun y => l (F y) (ψ y) :=
  (hF.prod hψ).comp (f := fun p : RealExteriorMatrix ι × V => lC l p.1 p.2) ((lC l).contDiff.comp contDiff_fst |>.clm_apply contDiff_snd)
theorem cont_ap (hF : Continuous F) (hψ : Continuous ψ) : Continuous fun y => l (F y) (ψ y) :=
  ((lC l).continuous.comp hF).clm_apply hψ
theorem cs_ap (c : HasCompactSupport F) : HasCompactSupport fun y => l (F y) (ψ y) :=
  HasCompactSupport.intro c.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
theorem dR_bilinear_apply (hF : IsLocallySmoothRestriction L F) (hψ : IsLocallySmoothRestriction L ψ) (Z x) : rightLieDerivative₂ L Z (fun y => l (F y) (ψ y)) x = l (rightLieDerivative₂ L Z F x) (ψ x) + l (F x) (rightLieDerivative₂ L Z ψ x) := by
  have a := (lC l).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF.hR Z x)
  have := (HasDerivAt.clm_apply a (hψ.hR Z x)).deriv
  simp only [L.ex_zero, mul_one, Function.comp_def] at this
  exact this
theorem dL_bilinear_leibniz (hF : IsLocallySmoothRestriction L F) (hψ : IsLocallySmoothRestriction L ψ) (Z x) : dL L Z (fun y => l (F y) (ψ y)) x = l (dL L Z F x) (ψ x) + l (F x) (dL L Z ψ x) := by
  have a := (lC l).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF.hL Z x)
  have := (HasDerivAt.clm_apply a (hψ.hL Z x)).deriv
  simp only [L.ex_zero, one_mul, Function.comp_def] at this
  exact this
theorem integral_by_parts_dR (hF : IsLocallySmoothRestriction L F) (c : HasCompactSupport F) (hψ : IsLocallySmoothRestriction L ψ) (Z : L.g) :
    ∫ y, l (F y) (rightLieDerivative₂ L Z ψ y) ∂μ = -∫ y, l (rightLieDerivative₂ L Z F y) (ψ y) ∂μ := by
  have h0 := integral_dR_eq_zero μ (smooth_bilinear_apply l hF hψ) (cs_ap l c) Z
  simp only [dR_bilinear_apply l hF hψ] at h0
  rw [integral_add ((cont_ap l (hF.smooth_rightLieDerivative Z).cont hψ.cont).integrable_of_hasCompactSupport (cs_ap l (cs_R c Z)))
    ((cont_ap l hF.cont (hψ.smooth_rightLieDerivative Z).cont).integrable_of_hasCompactSupport (cs_ap l c))] at h0
  exact eq_neg_of_add_eq_zero_right h0
theorem integral_by_parts_dL (hF : IsLocallySmoothRestriction L F) (c : HasCompactSupport F) (hψ : IsLocallySmoothRestriction L ψ) (Z : L.g) :
    ∫ y, l (F y) (dL L Z ψ y) ∂μ = -∫ y, l (dL L Z F y) (ψ y) ∂μ := by
  have h0 := integral_dL_eq_zero μ (smooth_bilinear_apply l hF hψ) (cs_ap l c) Z
  simp only [dL_bilinear_leibniz l hF hψ] at h0
  rw [integral_add ((cont_ap l (hF.dL Z).cont hψ.cont).integrable_of_hasCompactSupport (cs_ap l (cs_L c Z)))
    ((cont_ap l hF.cont (hψ.dL Z).cont).integrable_of_hasCompactSupport (cs_ap l c))] at h0
  exact eq_neg_of_add_eq_zero_right h0
end act
variable {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
theorem dR_linearMap_comp (f : E →ₗ[ℝ] F') {φ : G → E} (h : IsLocallySmoothRestriction L φ) (Z x) : rightLieDerivative₂ L Z (fun y => f (φ y)) x = f (rightLieDerivative₂ L Z φ x) :=
  ((LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h.hR Z x)).deriv
theorem dL_linearMap_comp (f : E →ₗ[ℝ] F') {φ : G → E} (h : IsLocallySmoothRestriction L φ) (Z x) : dL L Z (fun y => f (φ y)) x = f (dL L Z φ x) :=
  ((LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h.hL Z x)).deriv
theorem smooth_linearMap_comp (f : E →ₗ[ℝ] F') {φ : G → E} (h : IsLocallySmoothRestriction L φ) : IsLocallySmoothRestriction L fun y => f (φ y) :=
  h.comp (LinearMap.toContinuousLinearMap f).contDiff
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
structure HomotopyKernelHypotheses (Ψ : G → RealExteriorMatrix ι) : Prop where
  sm : IsLocallySmoothRestriction S.toLG Ψ
  ch : ∀ x, S.dl Ψ x = S.dr Ψ x
  dg : ∀ y (P Q : Finset ι), P.card ≠ Q.card → Ψ y P Q = 0
variable (Ψ : G → RealExteriorMatrix ι)
def XX (y : G) : RealExteriorMatrix ι := Ψ y * S.N y
def PP (t : ℝ) (y : G) : RealExteriorMatrix ι := eS (1 - t) (XX S Ψ y * τ t)
def HomotopyFluxTerm (t : ℝ) (a : ι) (y : G) : RealExteriorMatrix ι := eS (1 - t) (Ψ y * ep a * S.N y * τ t) * ioL (S.pt y)
def HomotopyIntegrand (t : ℝ) (j : ι) (y : G) : RealExteriorMatrix ι := ep j * PP S Ψ t y * ioL (S.pt y)
variable {S Ψ}
theorem smooth_XX (h : HomotopyKernelHypotheses S Ψ) : IsLocallySmoothRestriction S.toLG (XX S Ψ) := h.sm.mul S.smooth_N
theorem smooth_PP (h : HomotopyKernelHypotheses S Ψ) (t) : IsLocallySmoothRestriction S.toLG (PP S Ψ t) := smooth_linearMap_comp (eS (1 - t)) ((smooth_XX h).mc _)
theorem smooth_ioL_pt : IsLocallySmoothRestriction S.toLG fun y => ioL (S.pt y) := smooth_linearMap_comp ioL S.smooth_pt₂
theorem smooth_eS_one_sub (h : HomotopyKernelHypotheses S Ψ) (t a) : IsLocallySmoothRestriction S.toLG fun y => eS (1 - t) (Ψ y * ep a * S.N y * τ t) :=
  smooth_linearMap_comp (eS (1 - t)) (((h.sm.mc _).mul S.smooth_N).mc _)
theorem smooth_FF (h : HomotopyKernelHypotheses S Ψ) (t a) : IsLocallySmoothRestriction S.toLG (HomotopyFluxTerm S Ψ t a) := (smooth_eS_one_sub h t a).mul smooth_ioL_pt
theorem smooth_HH (h : HomotopyKernelHypotheses S Ψ) (t j) : IsLocallySmoothRestriction S.toLG (HomotopyIntegrand S Ψ t j) := ((smooth_PP h t).cm _).mul smooth_ioL_pt
theorem dR_FF_eq_add (h : HomotopyKernelHypotheses S Ψ) (t a y) : rightLieDerivative₂ S.toLG (S.Y a) (HomotopyFluxTerm S Ψ t a) y =
    eS (1 - t) (rightLieDerivative₂ S.toLG (S.Y a) Ψ y * ep a * S.N y * τ t) * ioL (S.pt y) +
    eS (1 - t) (Ψ y * (ep a * rightLieDerivative₂ S.toLG (S.Y a) S.N y) * τ t) * ioL (S.pt y) +
    eS (1 - t) (Ψ y * ep a * S.N y * τ t) * ioL (rightLieDerivative₂ S.toLG (S.Y a) S.pt y) := by
  have a1 := rightDeriv_fun_mul (smooth_eS_one_sub h t a) (smooth_ioL_pt (S := S)) (S.Y a) y
  have a2 := dR_linearMap_comp (eS (1 - t)) (((h.sm.mc (ep a)).mul S.smooth_N).mc (τ t)) (S.Y a) y
  have a3 := dR_linearMap_comp ioL S.smooth_pt₂ (S.Y a) y
  have a4 := dR_mul_const ((h.sm.mc (ep a)).mul S.smooth_N) (τ t) (S.Y a) y
  have a5 := rightDeriv_fun_mul (h.sm.mc (ep a)) S.smooth_N (S.Y a) y
  have a6 := dR_mul_const h.sm (ep a) (S.Y a) y
  rw [show HomotopyFluxTerm S Ψ t a = fun y => eS (1 - t) (Ψ y * ep a * S.N y * τ t) * ioL (S.pt y) from rfl, a1, a2, a3, a4, a5, a6]
  simp only [add_mul, map_add, mul_assoc]
theorem dL_HH_eq_add (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (t j y) : dL S.toLG (S.Y j) (HomotopyIntegrand S Ψ t j) y =
    ep j * eS (1 - t) (dL S.toLG (S.Y j) Ψ y * S.N y * τ t) * ioL (S.pt y) +
    ep j * eS (1 - t) (XX S Ψ y * nn S j * τ t) * ioL (S.pt y) +
    ep j * PP S Ψ t y * ioL (xi S j (S.pt y)) := by
  have a1 := leftDeriv_fun_mul ((smooth_PP e t).cm (ep j)) (smooth_ioL_pt (S := S)) (S.Y j) y
  have a2 := dL_const_mul (smooth_PP e t) (ep j) (S.Y j) y
  have a3 := dL_linearMap_comp (eS (1 - t)) ((smooth_XX e).mc (τ t)) (S.Y j) y
  have a4 := dL_mul_const (smooth_XX e) (τ t) (S.Y j) y
  have a5 := leftDeriv_fun_mul e.sm S.smooth_N (S.Y j) y
  have a6 := dL_linearMap_comp ioL S.smooth_pt₂ (S.Y j) y
  rw [show HomotopyIntegrand S Ψ t j = fun y => ep j * PP S Ψ t y * ioL (S.pt y) from rfl, a1, a2,
    show PP S Ψ t = fun y => eS (1 - t) (XX S Ψ y * τ t) from rfl, a3, a4, a6, h.dL_pt_eq_xi,
    show XX S Ψ = fun y => Ψ y * S.N y from rfl, a5, h.dL_N_eq_mul_nn]
  simp only [add_mul, map_add, mul_add, mul_assoc]
theorem even_Y (e : HomotopyKernelHypotheses S Ψ) (t : ℝ) (y : G) : par (XX S Ψ y * τ t) = XX S Ψ y * τ t :=
  par_deg (deg_mul (deg_mul (e.dg y) (Lam_deg _)) (τ_deg t))
theorem EE_PP_eq_sum (e : HomotopyKernelHypotheses S Ψ) (t y) : FockContractionOperator (PP S Ψ t y) = ∑ j, ep j * PP S Ψ t y * io j := by
  rw [fockContractionOperator_apply, PP, ← eS_par_comm, even_Y e]
theorem L3 (t : ℝ) (y : G) : ∑ a, eS (1 - t) (Ψ y * ep a * S.N y * τ t) * ioL (rightLieDerivative₂ S.toLG (S.Y a) S.pt y) =
    ∑ i, eS (1 - t) (XX S Ψ y * ep i * τ t) * io i := by
  have e1 : ∀ a, ioL (rightLieDerivative₂ S.toLG (S.Y a) S.pt y) = ∑ i, S.D y i a • io i := fun a => rfl
  have e2 : ∀ i, XX S Ψ y * ep i * τ t = ∑ a, S.D y i a • (Ψ y * ep a * S.N y * τ t) := fun i => by
    rw [XX, mul_assoc (Ψ y), N_mul_ep]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp only [e1, e2, Finset.mul_sum, map_sum, map_smul, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_comm
theorem L4 (t : ℝ) (y : G) : eS (1 - t) (XX S Ψ y * dτ t) = ∑ i, eS (1 - t) (XX S Ψ y * ep i * τ t) * io i := by
  simp only [dτ, Finset.mul_sum, map_sum, ← eS_mul_io, mul_assoc]
theorem comm_τ {m : RealExteriorMatrix ι} (h : ∀ P Q : Finset ι, P.card ≠ Q.card → m P Q = 0) (t : ℝ) : m * τ t = τ t * m := by
  ext P Q
  simp only [τ, diagonal_mul, mul_diagonal]
  by_cases e : P.card = Q.card
  · rw [e, mul_comm]
  · simp [h P Q e]
theorem L8 (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (t : ℝ) (y : G) :
    ∑ j, (ep j * eS (1 - t) (XX S Ψ y * nn S j * τ t) * ioL (S.pt y) + ep j * PP S Ψ t y * ioL (AA S j *ᵥ S.pt y) -
      ep j * PP S Ψ t y * ioL (S.pt y) * nn S j) = 0 := by
  set Y := XX S Ψ y * τ t with hY
  have hP : PP S Ψ t y = eS (1 - t) Y := rfl
  have t1 : ∀ j, ep j * eS (1 - t) (XX S Ψ y * nn S j * τ t) * ioL (S.pt y) + ep j * PP S Ψ t y * ioL (AA S j *ᵥ S.pt y) -
      ep j * PP S Ψ t y * ioL (S.pt y) * nn S j = (eS (1 - t) ((ep j * nn S j) * Y) - (ep j * nn S j) * PP S Ψ t y) * ioL (S.pt y) := fun j => by
    have b := ioL_commutator_dLam_transpose (AA S j) (S.pt y)
    have d := eS_commutator_dLam (AA S j)ᵀ (1 - t) Y
    rw [map_sub, ← hP, show dLam (AA S j)ᵀ = nn S j from rfl] at d
    have g : ioL (S.pt y) * nn S j = nn S j * ioL (S.pt y) + ioL (AA S j *ᵥ S.pt y) := by
      rw [← b, nn]; abel
    have x1 : XX S Ψ y * nn S j * τ t = Y * nn S j := by
      rw [hY, mul_assoc, show nn S j * τ t = τ t * nn S j from comm_τ (dLam_deg _) t, ← mul_assoc]
    have d' : eS (1 - t) (Y * nn S j) = eS (1 - t) (nn S j * Y) - (nn S j * PP S Ψ t y - PP S Ψ t y * nn S j) := by
      rw [← d]; abel
    rw [x1, d', mul_assoc (ep j) (nn S j) Y, eS_ep_mul, mul_assoc (ep j * PP S Ψ t y), g]
    simp only [mul_add, mul_sub, sub_mul, add_mul, mul_assoc]
    abel
  simp only [t1, ← Finset.sum_mul, Finset.sum_sub_distrib, ← map_sum, sum_nn, zero_mul, map_zero, sub_zero]
theorem kernel_time_deriv_eq_sum_group_deriv (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (t : ℝ) (y : G) :
    -∑ a, rightLieDerivative₂ S.toLG (S.Y a) (HomotopyFluxTerm S Ψ t a) y + (-FockContractionOperator (PP S Ψ t y) + eS (1 - t) (XX S Ψ y * dτ t)) +
      ∑ j, dL S.toLG (S.Y j) (HomotopyIntegrand S Ψ t j) y - ∑ j, ep j * PP S Ψ t y * ioL (S.pt y) * nn S j = 0 := by
  have l2 : ∑ a, eS (1 - t) (Ψ y * (ep a * rightLieDerivative₂ S.toLG (S.Y a) S.N y) * τ t) * ioL (S.pt y) = 0 := by
    rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, show ∑ a, ep a * rightLieDerivative₂ S.toLG (S.Y a) S.N y = 0 from S.sum_eps_N y]
    simp
  have l1 : ∑ a, eS (1 - t) (rightLieDerivative₂ S.toLG (S.Y a) Ψ y * ep a * S.N y * τ t) * ioL (S.pt y) = eS (1 - t) (S.dr Ψ y * S.N y * τ t) * ioL (S.pt y) := by
    rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul, ← Finset.sum_mul]; rfl
  have l6 : ∑ j, ep j * eS (1 - t) (dL S.toLG (S.Y j) Ψ y * S.N y * τ t) * ioL (S.pt y) = eS (1 - t) (S.dl Ψ y * S.N y * τ t) * ioL (S.pt y) := by
    simp only [← eS_ep_mul, mul_assoc]
    rw [← Finset.sum_mul, ← map_sum]
    simp only [Sym.dl, Finset.sum_mul, mul_assoc]
  have l7 : ∀ j, ioL (xi S j (S.pt y)) = io j + ioL (AA S j *ᵥ S.pt y) := fun j => by
    rw [xi, map_add, ioL_single]
  simp only [dR_FF_eq_add e, dL_HH_eq_add h e, Finset.sum_add_distrib, l1, l2, L3, l6, EE_PP_eq_sum e, L4, l7, mul_add, ← e.ch y]
  have l8 := L8 h e t y
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at l8
  refine Eq.trans ?_ l8
  abel
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {om : (ι → ℝ) → V}
theorem fock_leibniz_identity_PP (e : HomotopyKernelHypotheses S Ψ) (t : ℝ) (y : G) (i : ι) : S.pt y i • PP S Ψ t y = (1 - t) • (ep i * PP S Ψ t y * ioL (S.pt y)) +
    PP S Ψ t y * ioL (S.pt y) * ep i + t • ∑ a, S.D y i a • HomotopyFluxTerm S Ψ t a y := by
  have a1 : ∑ a, S.D y i a • HomotopyFluxTerm S Ψ t a y = eS (1 - t) (XX S Ψ y * ep i * τ t) * ioL (S.pt y) := by
    have e2 : XX S Ψ y * ep i * τ t = ∑ a, S.D y i a • (Ψ y * ep a * S.N y * τ t) := by
      rw [XX, mul_assoc (Ψ y), N_mul_ep]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    simp only [HomotopyFluxTerm, e2, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  have a2 := eS_mul_ep (1 - t) i (XX S Ψ y * τ t)
  rw [even_Y e, mul_assoc, tau_mul_ep, mul_smul_comm, map_smul, ← mul_assoc] at a2
  have hP : eS (1 - t) (XX S Ψ y * τ t) = PP S Ψ t y := rfl
  rw [hP] at a2
  have a3 := eq_sub_of_add_eq (ioL_anticommutator_ep (S.pt y) i)
  have a4 : PP S Ψ t y * ioL (S.pt y) * ep i = S.pt y i • PP S Ψ t y - PP S Ψ t y * ep i * ioL (S.pt y) := by
    rw [mul_assoc, a3, mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
  rw [a1, a4, a2]
  simp only [add_mul, smul_mul_assoc, mul_assoc]
  module
variable (S) in
def ChartLieDeriv (om : (ι → ℝ) → V) (j : ι) (w : ι → ℝ) : V := fderiv ℝ om w (xi S j w) + l (nn S j) (om w)
def dF (om : (ι → ℝ) → V) (w : ι → ℝ) : V := ∑ i, l (ep i) (fderiv ℝ om w (Pi.single i 1))
variable (S Ψ) in
def dP (t : ℝ) (y : G) : RealExteriorMatrix ι := -FockContractionOperator (PP S Ψ t y) + eS (1 - t) (XX S Ψ y * dτ t)
variable (S) in
def psi (om : (ι → ℝ) → V) (t : ℝ) (y : G) : V := om (t • S.pt y)
section
variable (hom : ContDiffOn ℝ ∞ om S.U) {t : ℝ} (ht : ∀ y, t • S.pt y ∈ S.U)
include hom ht
theorem contDiffAt_om_smul_pt (y : G) : ContDiffAt ℝ ∞ om (t • S.pt y) := hom.contDiffAt (S.U_open.mem_nhds (ht y))
theorem smooth_psi₂ : IsLocallySmoothRestriction S.toLG (psi S om t) :=
  IsLocallySmoothRestriction.comp_at (φ := fun y => t • S.pt y) ((smooth_const_lieGroup t).smul S.smooth_pt₂)
    fun x => Filter.eventually_of_mem (S.U_open.mem_nhds (ht x)) fun v hv => hom.contDiffAt (S.U_open.mem_nhds hv)
theorem rightDeriv_scaledPullback (Z y) : rightLieDerivative₂ S.toLG Z (psi S om t) y = t • fderiv ℝ om (t • S.pt y) (rightLieDerivative₂ S.toLG Z S.pt y) := by
  have d := ((contDiffAt_om_smul_pt hom ht y).differentiableAt (by simp)).hasFDerivAt
  have c := (S.smooth_pt₂.hR Z y).const_smul t
  have := (d.comp_hasDerivAt_of_eq (0 : ℝ) c (by simp [S.toLG.ex_zero])).deriv
  simpa [rightLieDerivative₂, psi, Function.comp_def] using this
theorem dL_psi_eq_smul_fderiv (Z y) : dL S.toLG Z (psi S om t) y = t • fderiv ℝ om (t • S.pt y) (dL S.toLG Z S.pt y) := by
  have d := ((contDiffAt_om_smul_pt hom ht y).differentiableAt (by simp)).hasFDerivAt
  have c := (S.smooth_pt₂.hL Z y).const_smul t
  have := (d.comp_hasDerivAt_of_eq (0 : ℝ) c (by simp [S.toLG.ex_zero])).deriv
  simpa [dL, psi, Function.comp_def] using this
end
theorem vec (T : (ι → ℝ) →L[ℝ] V) (u : ι → ℝ) : T u = ∑ i, u i • T (Pi.single i 1) := by
  conv_lhs => rw [show u = ∑ i, u i • (Pi.single i 1 : ι → ℝ) by ext; simp [Pi.single_apply]]
  simp
theorem lmul (a b : RealExteriorMatrix ι) (x : V) : l a (l b x) = l (a * b) x := by rw [map_mul]; rfl
theorem homotopy_formula_pointwise (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (hom : ContDiffOn ℝ ∞ om S.U) {t : ℝ} (ht : ∀ y, t • S.pt y ∈ S.U) (y : G) :
    l (dP S Ψ t y) (psi S om t y) + l (PP S Ψ t y) (fderiv ℝ om (t • S.pt y) (S.pt y)) =
      ∑ j, l (ep j) (l (PP S Ψ t y * ioL (S.pt y)) (ChartLieDeriv S l om j (t • S.pt y))) +
      l (PP S Ψ t y * ioL (S.pt y)) (dF l om (t • S.pt y)) +
      ∑ a, rightLieDerivative₂ S.toLG (S.Y a) (fun y => l (HomotopyFluxTerm S Ψ t a y) (psi S om t y)) y -
      ∑ j, dL S.toLG (S.Y j) (fun y => l (HomotopyIntegrand S Ψ t j y) (psi S om t y)) y := by
  have sp := smooth_psi₂ hom ht
  simp only [dR_bilinear_apply l (smooth_FF e t _) sp, dL_bilinear_leibniz l (smooth_HH e t _) sp, rightDeriv_scaledPullback hom ht, dL_psi_eq_smul_fderiv hom ht, h.dL_pt_eq_xi]
  set T := fderiv ℝ om (t • S.pt y)
  set P := PP S Ψ t y
  set I := ioL (S.pt y)
  set ψ := psi S om t y
  have c := kernel_time_deriv_eq_sum_group_deriv h e t y
  have c' : dP S Ψ t y = ∑ a, rightLieDerivative₂ S.toLG (S.Y a) (HomotopyFluxTerm S Ψ t a) y - ∑ j, dL S.toLG (S.Y j) (HomotopyIntegrand S Ψ t j) y +
      ∑ j, ep j * P * I * nn S j := by
    rw [dP, ← sub_eq_zero, ← c]; abel
  have A : l P (T (S.pt y)) = ∑ i, (1 - t) • l (ep i * P * I) (T (Pi.single i 1)) + ∑ i, l (P * I * ep i) (T (Pi.single i 1)) +
      ∑ i, t • ∑ a, S.D y i a • l (HomotopyFluxTerm S Ψ t a y) (T (Pi.single i 1)) := by
    rw [vec T, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have m : S.pt y i • P = (1 - t) • (ep i * P * I) + P * I * ep i + t • ∑ a, S.D y i a • HomotopyFluxTerm S Ψ t a y := fock_leibniz_identity_PP e t y i
    rw [map_smul, ← ContinuousLinearMap.smul_apply, ← map_smul, m, map_add, map_add, map_smul, map_smul, map_sum]
    simp only [map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  have B : l (P * I) (dF l om (t • S.pt y)) = ∑ i, l (P * I * ep i) (T (Pi.single i 1)) := by
    simp only [dF, map_sum, lmul]; rfl
  have C : ∑ a, l (HomotopyFluxTerm S Ψ t a y) (t • T (rightLieDerivative₂ S.toLG (S.Y a) S.pt y)) = ∑ i, t • ∑ a, S.D y i a • l (HomotopyFluxTerm S Ψ t a y) (T (Pi.single i 1)) := by
    have e1 : ∀ a, T (rightLieDerivative₂ S.toLG (S.Y a) S.pt y) = ∑ i, S.D y i a • T (Pi.single i 1) := fun a => vec T _
    simp only [e1, map_smul, map_sum, Finset.smul_sum]
    exact Finset.sum_comm
  have D : ∀ j, l (ep j) (l (P * I) (ChartLieDeriv S l om j (t • S.pt y))) - l (HomotopyIntegrand S Ψ t j y) (t • T (xi S j (S.pt y))) =
      (1 - t) • l (ep j * P * I) (T (Pi.single j 1)) + l (ep j * P * I * nn S j) ψ := fun j => by
    have x1 : xi S j (t • S.pt y) = Pi.single j 1 + t • (AA S j *ᵥ S.pt y) := by rw [xi, mulVec_smul]
    have x2 : xi S j (S.pt y) = Pi.single j 1 + AA S j *ᵥ S.pt y := rfl
    have hh : HomotopyIntegrand S Ψ t j y = ep j * P * I := rfl
    have m1 : ep j * (P * I) = ep j * P * I := by rw [mul_assoc]
    have lj : ChartLieDeriv S l om j (t • S.pt y) = T (Pi.single j 1) + t • T (AA S j *ᵥ S.pt y) + l (nn S j) ψ := by
      rw [ChartLieDeriv]; show T _ + _ = _; rw [x1, map_add, map_smul]; rfl
    rw [lj, lmul, m1, x2, hh, ← lmul l _ (nn S j)]
    simp only [map_add, map_smul]
    module
  rw [c', A]
  simp only [map_add, map_sub, map_sum, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have D2 : ∑ j, l (ep j) (l (P * I) (ChartLieDeriv S l om j (t • S.pt y))) = ∑ x, l (HomotopyIntegrand S Ψ t x y) (t • T (xi S x (S.pt y))) +
      ∑ i, (1 - t) • l (ep i * P * I) (T (Pi.single i 1)) + ∑ i, l (ep i * P * I * nn S i) ψ := by
    have := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun j _ => D j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  rw [B, C, D2]
  abel
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {om : (ι → ℝ) → V}
theorem τ_cont : Continuous (τ : ℝ → RealExteriorMatrix ι) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_tau t).continuousAt
theorem dτ_cont : Continuous (dτ : ℝ → RealExteriorMatrix ι) := by
  unfold dτ
  exact continuous_finset_sum _ fun i _ => (continuous_const.mul τ_cont).mul continuous_const
theorem continuous_eS {Z : Type} [TopologicalSpace Z] {a : Z → ℝ} {b : Z → RealExteriorMatrix ι} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => eS (a z) (b z) := by
  simp only [eS_apply_eq_sum]
  refine continuous_finset_sum _ fun k _ => ((ha.pow k).div_const _).smul ?_
  exact (LinearMap.toContinuousLinearMap (FockContractionOperator ^ k : Module.End ℝ (RealExteriorMatrix ι))).continuous.comp hb
theorem continuous_PP₂ (e : HomotopyKernelHypotheses S Ψ) : Continuous fun z : ℝ × G => PP S Ψ z.1 z.2 :=
  continuous_eS (by fun_prop) (((smooth_XX e).cont.comp continuous_snd).mul (τ_cont.comp continuous_fst))
theorem cont_dP (e : HomotopyKernelHypotheses S Ψ) : Continuous fun z : ℝ × G => dP S Ψ z.1 z.2 := by
  unfold dP
  exact (((LinearMap.toContinuousLinearMap (FockContractionOperator : Module.End ℝ (RealExteriorMatrix ι))).continuous.comp (continuous_PP₂ e)).neg).add
    (continuous_eS (by fun_prop) (((smooth_XX e).cont.comp continuous_snd).mul (dτ_cont.comp continuous_fst)))
theorem continuous_ioL_pt : Continuous fun y => (ioL (S.pt y) : RealExteriorMatrix ι) :=
  (LinearMap.toContinuousLinearMap (ioL : (ι → ℝ) →ₗ[ℝ] RealExteriorMatrix ι)).continuous.comp S.smooth_pt₂.cont
theorem PP_eq_zero_of_eq_zero {y : G} (h : Ψ y = 0) (t : ℝ) : PP S Ψ t y = 0 := by simp [PP, XX, h]
theorem dP_z {y : G} (h : Ψ y = 0) (t : ℝ) : dP S Ψ t y = 0 := by simp [dP, PP, XX, h]
theorem integral_unitInterval_deriv {f f' : ℝ → V} (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) (c : ContinuousOn f' (Icc 0 1)) :
    ∫ t : I, f' t = f 1 - f 0 := by
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h t (by simpa using ht)) ?_
  exact (by simpa using c : ContinuousOn f' (uIcc 0 1)).intervalIntegrable
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {om : (ι → ℝ) → V}
variable (S) in
def wz (z : I × G) : ι → ℝ := (z.1 : ℝ) • S.pt z.2
variable (S Ψ) in
def TT (ϕ : (ι → ℝ) → V) : V := ∫ z : I × G, l (PP S Ψ z.1 z.2 * ioL (S.pt z.2)) (ϕ (wz S z)) ∂(volume.prod μ)
theorem cz {Z : Type} [TopologicalSpace Z] {F : Z → RealExteriorMatrix ι} {ψ : Z → V} (hF : Continuous F) (hψ : Continuous ψ) :
    Continuous fun z => l (F z) (ψ z) := ((lC l).continuous.comp hF).clm_apply hψ
theorem continuous_wz : Continuous (wz S) := (continuous_subtype_val.comp continuous_fst).smul (S.smooth_pt₂.cont.comp continuous_snd)
theorem wz_mem_U (h : Aff S) (z) : wz S z ∈ S.U := h.cvx _ (S.pt_mem z.2) _ z.1.2.1 z.1.2.2
theorem cs_Z {f : I × G → V} (cs : HasCompactSupport Ψ) (hf : ∀ z, Ψ z.2 = 0 → f z = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_univ.prod cs.isCompact) fun z hz =>
    hf z (image_eq_zero_of_notMem_tsupport fun c => hz ⟨mem_univ _, c⟩)
theorem c_pair : Continuous fun z : I × G => ((z.1 : ℝ), z.2) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
theorem continuous_PP_unitInterval (e : HomotopyKernelHypotheses S Ψ) : Continuous fun z : I × G => PP S Ψ z.1 z.2 := by
  show Continuous ((fun z : ℝ × G => PP S Ψ z.1 z.2) ∘ (fun z : I × G => ((z.1 : ℝ), z.2)))
  exact (continuous_PP₂ e).comp c_pair
theorem c_dPz (e : HomotopyKernelHypotheses S Ψ) : Continuous fun z : I × G => dP S Ψ z.1 z.2 := by
  show Continuous ((fun z : ℝ × G => dP S Ψ z.1 z.2) ∘ (fun z : I × G => ((z.1 : ℝ), z.2)))
  exact (cont_dP e).comp c_pair
theorem c_Pi (e : HomotopyKernelHypotheses S Ψ) : Continuous fun z : I × G => PP S Ψ z.1 z.2 * ioL (S.pt z.2) :=
  (continuous_PP_unitInterval e).mul (continuous_ioL_pt.comp continuous_snd)
section
variable (h : Aff S) (hom : ContDiffOn ℝ ∞ om S.U)
include h hom
theorem continuous_om_wz : Continuous fun z : I × G => om (wz S z) := hom.continuousOn.comp_continuous continuous_wz (wz_mem_U h)
theorem c_D : Continuous fun z : I × G => fderiv ℝ om (wz S z) :=
  (hom.continuousOn_fderiv_of_isOpen S.U_open (by simp)).comp_continuous continuous_wz (wz_mem_U h)
theorem continuous_chartLieDeriv_wz (j : ι) : Continuous fun z : I × G => ChartLieDeriv S l om j (wz S z) := by
  unfold ChartLieDeriv
  have x : Continuous fun z : I × G => xi S j (wz S z) := continuous_const.add (continuous_const.matrix_mulVec continuous_wz)
  exact ((c_D h hom).clm_apply x).add (cz l continuous_const (continuous_om_wz h hom))
theorem continuous_dF_wz : Continuous fun z : I × G => dF l om (wz S z) := by
  unfold dF
  exact continuous_finset_sum _ fun i _ => cz l continuous_const ((c_D h hom).clm_apply continuous_const)
end
variable (S Ψ) in
def HomotopyTimeDerivTerm (om : (ι → ℝ) → V) (z : I × G) : V :=
  l (dP S Ψ z.1 z.2) (om (wz S z)) + l (PP S Ψ z.1 z.2) (fderiv ℝ om (wz S z) (S.pt z.2))
variable (S Ψ) in
def HomotopyLieTerm (om : (ι → ℝ) → V) (z : I × G) : V :=
  ∑ j, l (ep j) (l (PP S Ψ z.1 z.2 * ioL (S.pt z.2)) (ChartLieDeriv S l om j (wz S z)))
variable (S Ψ) in
def HomotopyDifferentialTerm (om : (ι → ℝ) → V) (z : I × G) : V := l (PP S Ψ z.1 z.2 * ioL (S.pt z.2)) (dF l om (wz S z))
theorem hasCompactSupport_homotopyFluxTerm (cs : HasCompactSupport Ψ) (t a) : HasCompactSupport (HomotopyFluxTerm S Ψ t a) :=
  HasCompactSupport.intro cs.isCompact fun y hy => by simp [HomotopyFluxTerm, image_eq_zero_of_notMem_tsupport hy]
theorem hasCompactSupport_heckeCommutation (cs : HasCompactSupport Ψ) (t j) : HasCompactSupport (HomotopyIntegrand S Ψ t j) :=
  HasCompactSupport.intro cs.isCompact fun y hy => by simp [HomotopyIntegrand, PP_eq_zero_of_eq_zero (image_eq_zero_of_notMem_tsupport hy)]
section
variable (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (cs : HasCompactSupport Ψ) (hom : ContDiffOn ℝ ∞ om S.U)
include h e cs hom
theorem integrable_Gp : Integrable (HomotopyTimeDerivTerm S Ψ l om) (volume.prod μ) :=
  Continuous.integrable_of_hasCompactSupport ((cz l (c_dPz e) (continuous_om_wz h hom)).add (cz l (continuous_PP_unitInterval e) ((c_D h hom).clm_apply (S.smooth_pt₂.cont.comp continuous_snd))))
    (cs_Z cs fun z c => by simp [HomotopyTimeDerivTerm, dP_z c, PP_eq_zero_of_eq_zero c])
theorem integrable_PP_ioL_chartLieDeriv (j : ι) : Integrable (fun z : I × G => l (PP S Ψ z.1 z.2 * ioL (S.pt z.2)) (ChartLieDeriv S l om j (wz S z))) (volume.prod μ) :=
  Continuous.integrable_of_hasCompactSupport (cz l (c_Pi e) (continuous_chartLieDeriv_wz l h hom j)) (cs_Z cs fun z c => by simp [PP_eq_zero_of_eq_zero c])
theorem integrable_homotopyLieTerm : Integrable (HomotopyLieTerm S Ψ l om) (volume.prod μ) :=
  integrable_finset_sum _ fun j _ => (lC l (ep j)).integrable_comp (integrable_PP_ioL_chartLieDeriv μ l h e cs hom j)
theorem integrable_homotopyDifferentialTerm : Integrable (HomotopyDifferentialTerm S Ψ l om) (volume.prod μ) :=
  Continuous.integrable_of_hasCompactSupport (cz l (c_Pi e) (continuous_dF_wz l h hom)) (cs_Z cs fun z c => by simp [HomotopyDifferentialTerm, PP_eq_zero_of_eq_zero c])
theorem slice (t : I) : ∫ y, (HomotopyTimeDerivTerm S Ψ l om (t, y) - HomotopyLieTerm S Ψ l om (t, y) - HomotopyDifferentialTerm S Ψ l om (t, y)) ∂μ = 0 := by
  have ht : ∀ y, (t : ℝ) • S.pt y ∈ S.U := fun y => wz_mem_U h (t, y)
  have sp := smooth_psi₂ hom ht
  have e1 : ∀ y, HomotopyTimeDerivTerm S Ψ l om (t, y) - HomotopyLieTerm S Ψ l om (t, y) - HomotopyDifferentialTerm S Ψ l om (t, y) =
      ∑ a, rightLieDerivative₂ S.toLG (S.Y a) (fun y => l (HomotopyFluxTerm S Ψ t a y) (psi S om t y)) y -
      ∑ j, dL S.toLG (S.Y j) (fun y => l (HomotopyIntegrand S Ψ t j y) (psi S om t y)) y := fun y => by
    have := homotopy_formula_pointwise l h e hom ht y
    simp only [HomotopyTimeDerivTerm, HomotopyLieTerm, HomotopyDifferentialTerm, wz]
    rw [show psi S om (t : ℝ) y = om ((t : ℝ) • S.pt y) from rfl] at this
    rw [this]; abel
  simp only [e1]
  have s1 := fun a => smooth_bilinear_apply l (smooth_FF e (t : ℝ) a) sp
  have s2 := fun j => smooth_bilinear_apply l (smooth_HH e (t : ℝ) j) sp
  have c1 := fun a => cs_ap l (ψ := psi S om t) (hasCompactSupport_homotopyFluxTerm (S := S) cs (t : ℝ) a)
  have c2 := fun j => cs_ap l (ψ := psi S om t) (hasCompactSupport_heckeCommutation (S := S) cs (t : ℝ) j)
  have i1 := fun a => Continuous.integrable_of_hasCompactSupport (μ := μ) ((s1 a).smooth_rightLieDerivative (S.Y a)).cont (cs_R (c1 a) (S.Y a))
  have i2 := fun j => Continuous.integrable_of_hasCompactSupport (μ := μ) ((s2 j).dL (S.Y j)).cont (cs_L (c2 j) (S.Y j))
  rw [integral_sub (integrable_finset_sum _ fun a _ => i1 a) (integrable_finset_sum _ fun j _ => i2 j),
    integral_finset_sum _ fun a _ => i1 a, integral_finset_sum _ fun j _ => i2 j]
  simp only [integral_dR_eq_zero μ (s1 _) (c1 _), integral_dL_eq_zero μ (s2 _) (c2 _)]
  simp
end
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {om : (ι → ℝ) → V}
theorem exponentialPath_one (y : G) : PP S Ψ 1 y = XX S Ψ y := by simp [PP, τ_one, eS_zero_apply]
theorem exponentialPath_zero (e : HomotopyKernelHypotheses S Ψ) (y : G) : PP S Ψ 0 y = Ψ y ∅ ∅ • 1 := by
  have n : S.N y * pr 0 = pr 0 := by
    rw [Sym.N, ← pr_mul_Lam_comm, pr_zero_mul_Lam]
  have p : Ψ y * pr 0 = Ψ y ∅ ∅ • pr 0 := by
    ext P Q
    simp only [pr, mul_diagonal, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases c : Q = ∅
    · subst c
      by_cases d : P = ∅
      · subst d; simp
      · have : Ψ y P ∅ = 0 := e.dg y _ _ (by simpa using d)
        simp [this, d]
    · have : Q.card ≠ 0 := by simpa using c
      by_cases d : P = Q <;> simp [this, d]
  rw [PP, XX, τ_zero, sub_zero, mul_assoc, n, p, map_smul, eS_one_pr_zero]
theorem hasDerivAt_PP_om_smul_pt (e : HomotopyKernelHypotheses S Ψ) (hom : ContDiffOn ℝ ∞ om S.U) (y : G) {t : ℝ} (ht : t • S.pt y ∈ S.U) :
    HasDerivAt (fun t => l (PP S Ψ t y) (om (t • S.pt y)))
      (l (dP S Ψ t y) (om (t • S.pt y)) + l (PP S Ψ t y) (fderiv ℝ om (t • S.pt y) (S.pt y))) t := by
  have h1 : HasDerivAt (fun t => PP S Ψ t y) (dP S Ψ t y) t := hasDerivAt_eS_one_sub ((hasDerivAt_tau t).const_mul _)
  have h2 := ((hom.contDiffAt (S.U_open.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const (S.pt y))
  simp only [one_smul, id] at h2
  exact ((lC l).hasFDerivAt.comp_hasDerivAt t h1).clm_apply h2
theorem hc_g (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (hom : ContDiffOn ℝ ∞ om S.U) (y : G) : ContinuousOn (fun t : ℝ =>
    l (dP S Ψ t y) (om (t • S.pt y)) + l (PP S Ψ t y) (fderiv ℝ om (t • S.pt y) (S.pt y))) (Icc 0 1) := by
  have c1 : Continuous fun t : ℝ => dP S Ψ t y := by
    show Continuous ((fun z : ℝ × G => dP S Ψ z.1 z.2) ∘ fun t : ℝ => (t, y))
    exact (cont_dP e).comp (continuous_id.prodMk continuous_const)
  have c2 : Continuous fun t : ℝ => PP S Ψ t y := by
    show Continuous ((fun z : ℝ × G => PP S Ψ z.1 z.2) ∘ fun t : ℝ => (t, y))
    exact (continuous_PP₂ e).comp (continuous_id.prodMk continuous_const)
  have m : MapsTo (fun t : ℝ => t • S.pt y) (Icc 0 1) S.U := fun t ht => h.cvx _ (S.pt_mem y) t ht.1 ht.2
  have c0 : ContinuousOn (fun t : ℝ => t • S.pt y) (Icc 0 1) := (continuous_id.smul continuous_const).continuousOn
  have c3 : ContinuousOn (fun t : ℝ => om (t • S.pt y)) (Icc 0 1) := hom.continuousOn.comp c0 m
  have c4 : ContinuousOn (fun t : ℝ => fderiv ℝ om (t • S.pt y)) (Icc 0 1) :=
    (hom.continuousOn_fderiv_of_isOpen S.U_open (by simp)).comp c0 m
  exact (((lC l).continuous.comp c1).continuousOn.clm_apply c3).add
    (((lC l).continuous.comp c2).continuousOn.clm_apply (c4.clm_apply continuousOn_const))
theorem r3y (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (hom : ContDiffOn ℝ ∞ om S.U) (y : G) :
    ∫ x : I, HomotopyTimeDerivTerm S Ψ l om (x, y) = l (XX S Ψ y) (om (S.pt y)) - Ψ y ∅ ∅ • om 0 := by
  have := integral_unitInterval_deriv (f := fun t => l (PP S Ψ t y) (om (t • S.pt y))) (fun t ht => hasDerivAt_PP_om_smul_pt l e hom y (h.cvx _ (S.pt_mem y) t ht.1 ht.2)) (hc_g l h e hom y)
  refine (integral_congr_ae (.of_forall fun t => rfl)).trans (this.trans ?_)
  rw [exponentialPath_one, exponentialPath_zero e, one_smul, zero_smul, map_smul, map_one]
  rfl
theorem chart (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (cs : HasCompactSupport Ψ) (hom : ContDiffOn ℝ ∞ om S.U) (o : ∫ y, Ψ y ∅ ∅ ∂μ = 1) :
    ∫ y, l (XX S Ψ y) (om (S.pt y)) ∂μ - om 0 = ∑ j, l (ep j) (TT S Ψ μ l (ChartLieDeriv S l om j)) + TT S Ψ μ l (dF l om) := by
  have iG := integrable_Gp μ l h e cs hom
  have iA := integrable_homotopyLieTerm μ l h e cs hom
  have iB := integrable_homotopyDifferentialTerm μ l h e cs hom
  have iGA : Integrable (fun z => HomotopyTimeDerivTerm S Ψ l om z - HomotopyLieTerm S Ψ l om z) (volume.prod μ) := iG.sub iA
  have iGB : Integrable (fun z => HomotopyTimeDerivTerm S Ψ l om z - HomotopyLieTerm S Ψ l om z - HomotopyDifferentialTerm S Ψ l om z) (volume.prod μ) := iGA.sub iB
  have r0 : ∫ z, (HomotopyTimeDerivTerm S Ψ l om z - HomotopyLieTerm S Ψ l om z - HomotopyDifferentialTerm S Ψ l om z) ∂(volume.prod μ) = 0 := by
    rw [integral_prod _ iGB]
    simp only [slice μ l h e cs hom]; simp
  rw [integral_sub iGA iB, integral_sub iG iA, sub_sub, sub_eq_zero] at r0
  have r2 : ∫ z, HomotopyLieTerm S Ψ l om z ∂(volume.prod μ) = ∑ j, l (ep j) (TT S Ψ μ l (ChartLieDeriv S l om j)) := by
    rw [show HomotopyLieTerm S Ψ l om = fun z => ∑ j, lC l (ep j) (l (PP S Ψ z.1 z.2 * ioL (S.pt z.2)) (ChartLieDeriv S l om j (wz S z))) from rfl,
      integral_finset_sum _ fun j _ => (lC l (ep j)).integrable_comp (integrable_PP_ioL_chartLieDeriv μ l h e cs hom j)]
    exact Finset.sum_congr rfl fun j _ => (lC l (ep j)).integral_comp_comm (integrable_PP_ioL_chartLieDeriv μ l h e cs hom j)
  have r3 : ∫ z, HomotopyTimeDerivTerm S Ψ l om z ∂(volume.prod μ) =
      ∫ y, (l (XX S Ψ y) (om (S.pt y)) - Ψ y ∅ ∅ • om 0) ∂μ := by
    rw [integral_prod_symm _ iG]
    exact integral_congr_ae (.of_forall fun y => r3y l h e hom y)
  have i1 : Integrable (fun y => l (XX S Ψ y) (om (S.pt y))) μ := by
    have : Continuous fun y => om (S.pt y) := hom.continuousOn.comp_continuous S.smooth_pt₂.cont S.pt_mem
    exact Continuous.integrable_of_hasCompactSupport (cont_ap l (smooth_XX e).cont this)
      (cs_ap l (HasCompactSupport.intro cs.isCompact fun y hy => by simp [XX, image_eq_zero_of_notMem_tsupport hy]))
  have i2 : Integrable (fun y => Ψ y ∅ ∅) μ :=
    Continuous.integrable_of_hasCompactSupport (e.sm.ent ∅ ∅).cont (cs.comp_left (g := fun m : RealExteriorMatrix ι => m ∅ ∅) rfl)
  rw [r3, integral_sub i1 (i2.smul_const _), integral_smul_const, o, one_smul, r2] at r0
  rw [r0]; rfl
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {f : G → V}
def IsEquivariantForm₂ (S : Sym G A ι κ) (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) (f : G → V) : Prop := ∀ k ∈ S.K, ∀ x, f (x * k) = l (Lam (S.adp k))ᵀ (f x)
variable (S) in
def auxiliaryForm (se : (ι → ℝ) → G) (f : G → V) (w : ι → ℝ) : V := l (S.InverseExteriorFrameMatrix (se w)) (f (se w))
variable {se : (ι → ℝ) → G} (hs : ∀ w ∈ S.U, S.pt (se w) = w) (ef : IsEquivariantForm₂ S l f) (smf : IsLocallySmoothRestriction S.toLG f)
include hs ef
theorem lN (x : G) (v : V) : l (S.N x) (l (S.InverseExteriorFrameMatrix x) v) = v := by rw [lmul, S.N_mul_inverseExteriorFrameMatrix, map_one]; rfl
theorem lNi (x : G) (v : V) : l (S.InverseExteriorFrameMatrix x) (l (S.N x) v) = v := by rw [lmul, S.Ni_mul_N, map_one]; rfl
theorem omf_pt (x : G) : auxiliaryForm S l se f (S.pt x) = l (S.InverseExteriorFrameMatrix x) (f x) := by
  have e := hs _ (S.pt_mem x)
  have hk := S.pt_eq e.symm
  have : se (S.pt x) = x * (x⁻¹ * se (S.pt x)) := by group
  rw [auxiliaryForm]
  generalize x⁻¹ * se (S.pt x) = k at hk this
  rw [this, ef k hk, S.Ni_mul_right_of_mem_K hk, lmul, mul_assoc, Lam_LT (S.adjointP_orthogonal k hk), mul_one]
include smf
theorem smooth_apply_Ni : IsLocallySmoothRestriction S.toLG fun x => l (S.InverseExteriorFrameMatrix x) (f x) := smooth_bilinear_apply l S.smooth_Ni smf
theorem contDiffOn_omf : ContDiffOn ℝ ∞ (auxiliaryForm S l se f) S.U := fun w hw => by
  have := S.descent (smooth_bilinear_apply l S.smooth_Ni smf) (omf_pt l hs ef) (se w)
  rw [hs w hw] at this
  exact this.contDiffWithinAt
theorem smooth_omf_pt : IsLocallySmoothRestriction S.toLG fun x => auxiliaryForm S l se f (S.pt x) := by
  simp only [omf_pt l hs ef]; exact smooth_bilinear_apply l S.smooth_Ni smf
theorem dR_dL_omf_eq_fderiv (Z : S.g) : (∀ x, rightLieDerivative₂ S.toLG Z (fun x => auxiliaryForm S l se f (S.pt x)) x =
      fderiv ℝ (auxiliaryForm S l se f) (S.pt x) (rightLieDerivative₂ S.toLG Z S.pt x)) ∧
    ∀ x, dL S.toLG Z (fun x => auxiliaryForm S l se f (S.pt x)) x = fderiv ℝ (auxiliaryForm S l se f) (S.pt x) (dL S.toLG Z S.pt x) := by
  have d : ∀ x, HasFDerivAt (auxiliaryForm S l se f) (fderiv ℝ (auxiliaryForm S l se f) (S.pt x)) (S.pt x) := fun x =>
    (((contDiffOn_omf l hs ef smf).contDiffAt (S.U_open.mem_nhds (S.pt_mem x))).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact (((d x).comp_hasDerivAt_of_eq (0 : ℝ) (S.smooth_pt₂.hR Z x) (by simp [S.toLG.ex_zero])).deriv)
  · exact (((d x).comp_hasDerivAt_of_eq (0 : ℝ) (S.smooth_pt₂.hL Z x) (by simp [S.toLG.ex_zero])).deriv)
theorem Lj_omf_pt_eq_dL (h : Aff S) (j : ι) (x : G) : ChartLieDeriv S l (auxiliaryForm S l se f) j (S.pt x) = l (S.InverseExteriorFrameMatrix x) (dL S.toLG (S.Y j) f x) := by
  have e : f = fun x => l (S.N x) (auxiliaryForm S l se f (S.pt x)) := funext fun x => by rw [omf_pt l hs ef, lN l hs ef]
  have a := dL_bilinear_leibniz l (S.smooth_N) (smooth_omf_pt l hs ef smf) (S.Y j) x
  rw [← e, h.dL_N_eq_mul_nn, (dR_dL_omf_eq_fderiv l hs ef smf _).2, h.dL_pt_eq_xi, ← lmul] at a
  rw [a, ← map_add, lNi l hs ef, ChartLieDeriv, add_comm]
theorem dF_omf_pt (x : G) : dF l (auxiliaryForm S l se f) (S.pt x) = l (S.InverseExteriorFrameMatrix x) (∑ a, l (ep a) (rightLieDerivative₂ S.toLG (S.Y a) f x)) := by
  have e : f = fun x => l (S.N x) (auxiliaryForm S l se f (S.pt x)) := funext fun x => by rw [omf_pt l hs ef, lN l hs ef]
  set T := fderiv ℝ (auxiliaryForm S l se f) (S.pt x)
  have a : ∀ a, rightLieDerivative₂ S.toLG (S.Y a) f x = l (rightLieDerivative₂ S.toLG (S.Y a) S.N x) (auxiliaryForm S l se f (S.pt x)) + l (S.N x) (T (rightLieDerivative₂ S.toLG (S.Y a) S.pt x)) := fun a => by
    have := dR_bilinear_apply l (S.smooth_N) (smooth_omf_pt l hs ef smf) (S.Y a) x
    rw [← e, (dR_dL_omf_eq_fderiv l hs ef smf _).1] at this
    exact this
  have s0 : ∑ a, l (ep a * rightLieDerivative₂ S.toLG (S.Y a) S.N x) (auxiliaryForm S l se f (S.pt x)) = 0 := by
    rw [← ContinuousLinearMap.sum_apply, ← map_sum, show ∑ a, ep a * rightLieDerivative₂ S.toLG (S.Y a) S.N x = 0 from S.sum_eps_N x]; simp
  have s1 : ∑ a, l (ep a) (l (S.N x) (T (rightLieDerivative₂ S.toLG (S.Y a) S.pt x))) = l (S.N x) (dF l (auxiliaryForm S l se f) (S.pt x)) := by
    have v : ∀ a, T (rightLieDerivative₂ S.toLG (S.Y a) S.pt x) = ∑ i, S.D x i a • T (Pi.single i 1) := fun a => vec T _
    have n : ∀ i, l (S.N x * ep i) = ∑ a, S.D x i a • l (ep a * S.N x) := fun i => by
      rw [N_mul_ep, map_sum]; simp only [map_smul]
    simp only [dF, v, map_sum, map_smul, lmul, n, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, mul_assoc]
    exact Finset.sum_comm
  rw [← lNi l hs ef x (dF l _ _), ← s1]
  simp only [a, map_add, Finset.sum_add_distrib, lmul, s0, zero_add]
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {f : G → V}
variable (S Ψ) in
def HomotopyMatrixDensity (se : (ι → ℝ) → G) (z : I × G) : RealExteriorMatrix ι := PP S Ψ z.1 z.2 * ioL (S.pt z.2) * S.InverseExteriorFrameMatrix (se (wz S z))
variable (S Ψ) in
def FormHomotopyOperator (se : (ι → ℝ) → G) (g : G → V) : V := ∫ z : I × G, l (HomotopyMatrixDensity S Ψ se z) (g (se (wz S z))) ∂(volume.prod μ)
variable {se : (ι → ℝ) → G}
theorem TT_eq_formHomotopyOperator (h : Aff S) (hs : ∀ w ∈ S.U, S.pt (se w) = w) {ϕ : (ι → ℝ) → V} {g : G → V} (e : ∀ x, ϕ (S.pt x) = l (S.InverseExteriorFrameMatrix x) (g x)) :
    TT S Ψ μ l ϕ = FormHomotopyOperator S Ψ μ l se g := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  show l _ (ϕ (wz S z)) = l _ _
  rw [← hs _ (wz_mem_U h z), e, hs _ (wz_mem_U h z), lmul]; rfl
theorem core (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (cs : HasCompactSupport Ψ) (o : ∫ y, Ψ y ∅ ∅ ∂μ = 1)
    (hs : ∀ w ∈ S.U, S.pt (se w) = w) (ef : IsEquivariantForm₂ S l f) (smf : IsLocallySmoothRestriction S.toLG f) :
    ∫ y, l (Ψ y) (f y) ∂μ - f 1 = ∑ j, l (ep j) (FormHomotopyOperator S Ψ μ l se (dL S.toLG (S.Y j) f)) +
      FormHomotopyOperator S Ψ μ l se (fun x => ∑ a, l (ep a) (rightLieDerivative₂ S.toLG (S.Y a) f x)) := by
  have c := chart μ l h e cs (contDiffOn_omf l hs ef smf) o
  have e1 : ∀ y, l (XX S Ψ y) (auxiliaryForm S l se f (S.pt y)) = l (Ψ y) (f y) := fun y => by
    rw [omf_pt l hs ef, XX, ← lmul, lN l hs ef]
  have e2 : auxiliaryForm S l se f 0 = f 1 := by
    have := omf_pt l hs ef 1
    rw [S.pt_one, auxMatrixFunction_one, map_one] at this
    exact this
  simp only [e1, e2] at c
  rw [c]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [TT_eq_formHomotopyOperator μ l h hs (Lj_omf_pt_eq_dL l hs ef smf h j)]
  · exact TT_eq_formHomotopyOperator μ l h hs (dF_omf_pt l hs ef smf)
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {se : (ι → ℝ) → G}
  (pi' : G → V →L[ℝ] V) (α β : G → G)
variable (S Ψ) in
def hk (se : (ι → ℝ) → G) (a : G → V) (x : G) : V := FormHomotopyOperator S Ψ μ l se (fun g => pi' g (a (α g * x * β g)))
variable (S Ψ) in
def HomotopyDensityOperator (se : (ι → ℝ) → G) (z : I × G) : V →L[ℝ] V := (lC l (HomotopyMatrixDensity S Ψ se z)).comp (pi' (se (wz S z)))
variable {a : G → V}
section
variable (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (cs : HasCompactSupport Ψ) (hc : ContinuousOn se S.U) (cp : Continuous pi') (ca : Continuous α) (cb : Continuous β)
include h e hc
theorem c_s : Continuous fun z : I × G => se (wz S z) := hc.comp_continuous continuous_wz (wz_mem_U h)
theorem continuous_homotopyMatrixDensity : Continuous (HomotopyMatrixDensity S Ψ se) := (c_Pi e).mul (S.smooth_Ni.cont.comp (c_s h e hc))
include cp
theorem continuous_homotopyDensityOperator : Continuous (HomotopyDensityOperator S Ψ l pi' se) :=
  ((lC l).continuous.comp (continuous_homotopyMatrixDensity h e hc)).clm_comp (cp.comp (c_s h e hc))
omit h e hc cp in
include cs in
theorem hasCompactSupport_homotopyDensityOperator : HasCompactSupport (HomotopyDensityOperator S Ψ l pi' se) :=
  HasCompactSupport.intro (isCompact_univ.prod cs.isCompact) fun z hz => by
    have c : Ψ z.2 = 0 := image_eq_zero_of_notMem_tsupport fun c => hz ⟨mem_univ _, c⟩
    ext v; simp [HomotopyDensityOperator, HomotopyMatrixDensity, PP_eq_zero_of_eq_zero c, lC_apply]
include cs ca cb
theorem smooth_hk_of_smooth (sa : IsLocallySmoothRestriction S.toLG a) : IsLocallySmoothRestriction S.toLG (hk S Ψ μ l pi' α β se a) :=
  sa.par (volume.prod μ) (continuous_homotopyDensityOperator l pi' h e hc cp) (hasCompactSupport_homotopyDensityOperator l pi' cs) (ca.comp (c_s h e hc)) (cb.comp (c_s h e hc))
theorem dL_hk_eq_Tf (sa : IsLocallySmoothRestriction S.toLG a) (Z x) : dL S.toLG Z (hk S Ψ μ l pi' α β se a) x =
    FormHomotopyOperator S Ψ μ l se (fun g => pi' g (dL S.toLG Z (fun x => a (α g * x * β g)) x)) :=
  sa.par_L (volume.prod μ) (continuous_homotopyDensityOperator l pi' h e hc cp) (hasCompactSupport_homotopyDensityOperator l pi' cs) (ca.comp (c_s h e hc)) (cb.comp (c_s h e hc)) Z x
theorem dR_hk_eq_Tf (sa : IsLocallySmoothRestriction S.toLG a) (Z x) : rightLieDerivative₂ S.toLG Z (hk S Ψ μ l pi' α β se a) x =
    FormHomotopyOperator S Ψ μ l se (fun g => pi' g (rightLieDerivative₂ S.toLG Z (fun x => a (α g * x * β g)) x)) :=
  sa.par_R (volume.prod μ) (continuous_homotopyDensityOperator l pi' h e hc cp) (hasCompactSupport_homotopyDensityOperator l pi' cs) (ca.comp (c_s h e hc)) (cb.comp (c_s h e hc)) Z x
theorem hasCompactSupport_hk (c : HasCompactSupport a) : HasCompactSupport (hk S Ψ μ l pi' α β se a) := by
  have cg : Continuous fun z : I × G => α (se (wz S z)) := ca.comp (c_s h e hc)
  have cg' : Continuous fun z : I × G => β (se (wz S z)) := cb.comp (c_s h e hc)
  have K := ((hasCompactSupport_homotopyDensityOperator (S := S) (se := se) l pi' cs).isCompact.prod c.isCompact).image
    (f := fun p : (I × G) × G => (α (se (wz S p.1)))⁻¹ * p.2 * (β (se (wz S p.1)))⁻¹)
    (((cg.comp continuous_fst).inv.mul continuous_snd).mul (cg'.comp continuous_fst).inv)
  refine HasCompactSupport.intro K fun x hx => ?_
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  by_contra d
  have d' : HomotopyDensityOperator S Ψ l pi' se z (a (α (se (wz S z)) * x * β (se (wz S z)))) ≠ 0 := d
  have d1 : HomotopyDensityOperator S Ψ l pi' se z ≠ 0 := fun c0 => d' (by simp [c0])
  have d2 : a (α (se (wz S z)) * x * β (se (wz S z))) ≠ 0 := fun c0 => d' (by simp [c0])
  exact hx ⟨(z, _), ⟨subset_tsupport _ d1, subset_tsupport _ d2⟩, by simp [mul_assoc]⟩
end
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V)) {se : (ι → ℝ) → G} {k : G}
theorem Ni_eq_Lam_adp_of_mem_K (hk : k ∈ S.K) : S.InverseExteriorFrameMatrix k = Lam (S.adp k) := by
  have o := S.adjointP_orthogonal k hk
  have : ((S.adp k)ᵀ)⁻¹ = S.adp k := Matrix.inv_eq_right_inv o
  rw [Sym.InverseExteriorFrameMatrix, S.D_K hk, this]
theorem N_K (hk : k ∈ S.K) : S.N k = (Lam (S.adp k))ᵀ := by rw [Sym.N, S.D_K hk, Lam_transpose]
theorem PP_mul_left_of_mem_K (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (hk : k ∈ S.K) (hL : ∀ y, Ψ (k * y) = Lam (S.adp k) * Ψ y) (t : ℝ) (y : G) :
    PP S Ψ t (k * y) = Lam (S.adp k) * PP S Ψ t y * (Lam (S.adp k))ᵀ := by
  have o := S.adjointP_orthogonal k hk
  have c : (Lam (S.adp k))ᵀ * τ t = τ t * (Lam (S.adp k))ᵀ := by
    rw [← Lam_transpose]; exact comm_τ (Lam_deg _) t
  rw [PP, PP, ← eS_conj_Lam o, XX, XX, hL, h.N_m, N_K hk]
  congr 1
  simp only [mul_assoc, c]
theorem exists_Bm_mul_left_eq_Lam_mul (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (hk : k ∈ S.K) (hL : ∀ y, Ψ (k * y) = Lam (S.adp k) * Ψ y)
    (hs : ∀ w ∈ S.U, S.pt (se w) = w) (t : I) (y : G) : ∃ c ∈ S.K, se (wz S (t, k * y)) = k * se (wz S (t, y)) * c ∧
      HomotopyMatrixDensity S Ψ se (t, k * y) = Lam (S.adp k) * HomotopyMatrixDensity S Ψ se (t, y) * Lam (S.adp c) := by
  have o := S.adjointP_orthogonal k hk
  set s := se (wz S (t, y)) with hsd
  have p1 : S.pt s = wz S (t, y) := hs _ (wz_mem_U h _)
  have p2 : S.pt (se (wz S (t, k * y))) = S.adp k *ᵥ wz S (t, y) := by
    rw [hs _ (wz_mem_U h _)]; simp only [wz, S.pt_L hk, mulVec_smul]
  have p3 : S.pt (k * s) = S.pt (se (wz S (t, k * y))) := by rw [S.pt_L hk, p1, p2]
  have hc := S.pt_eq p3
  have e0 : se (wz S (t, k * y)) = k * s * ((k * s)⁻¹ * se (wz S (t, k * y))) := by group
  refine ⟨_, hc, e0, ?_⟩
  generalize (k * s)⁻¹ * se (wz S (t, k * y)) = c at hc e0
  show PP S Ψ t (k * y) * ioL (S.pt (k * y)) * S.InverseExteriorFrameMatrix (se (wz S (t, k * y))) =
    Lam (S.adp k) * (PP S Ψ t y * ioL (S.pt y) * S.InverseExteriorFrameMatrix s) * Lam (S.adp c)
  have q : ∀ X : RealExteriorMatrix ι, (Lam (S.adp k))ᵀ * (Lam (S.adp k) * X) = X := fun X => by
    rw [← mul_assoc, transpose_Lam_mul_Lam o, one_mul]
  rw [PP_mul_left_of_mem_K h e hk hL, S.pt_L hk, ← Lam_conj_ioL o, e0, S.Ni_mul_right_of_mem_K hc, h.Ni_mul, Ni_eq_Lam_adp_of_mem_K hk]
  simp only [mul_assoc, q]
theorem Tf_translate_K (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (cs : HasCompactSupport Ψ) (hc : ContinuousOn se S.U) (hs : ∀ w ∈ S.U, S.pt (se w) = w)
    (hk : k ∈ S.K) (hL : ∀ y, Ψ (k * y) = Lam (S.adp k) * Ψ y) {g : G → V} (eg : IsEquivariantForm₂ S l g) (cg : Continuous g)
    (Bf : V →L[ℝ] V) (cm : ∀ m v, Bf (l m v) = l m (Bf v)) :
    FormHomotopyOperator S Ψ μ l se (fun x => Bf (g (k⁻¹ * x))) = Bf (l (Lam (S.adp k)) (FormHomotopyOperator S Ψ μ l se g)) := by
  have o := S.adjointP_orthogonal k hk
  let T : I × G → I × G := fun z => (z.1, k * z.2)
  have mp : MeasurePreserving T (volume.prod μ) (volume.prod μ) :=
    (MeasurePreserving.id _).prod (measurePreserving_mul_left μ k)
  have emb : MeasurableEmbedding T := ((Homeomorph.refl I).prodCongr (Homeomorph.mulLeft k)).measurableEmbedding
  have p : ∀ z, l (HomotopyMatrixDensity S Ψ se (T z)) (Bf (g (k⁻¹ * se (wz S (T z))))) =
      (Bf.comp (lC l (Lam (S.adp k)))) (l (HomotopyMatrixDensity S Ψ se z) (g (se (wz S z)))) := fun z => by
    obtain ⟨c, hc', e1, e2⟩ := exists_Bm_mul_left_eq_Lam_mul h e hk hL hs z.1 z.2
    have oc := S.adjointP_orthogonal c hc'
    have e3 : k⁻¹ * (k * se (wz S z) * c) = se (wz S z) * c := by group
    show l (HomotopyMatrixDensity S Ψ se (z.1, k * z.2)) (Bf (g (k⁻¹ * se (wz S (z.1, k * z.2))))) = Bf (l _ (l (HomotopyMatrixDensity S Ψ se z) _))
    rw [e1, e3, eg c hc', cm, e2, lmul, cm, cm, lmul, mul_assoc (Lam (S.adp k) * _), Lam_LT oc, mul_one]
  rw [FormHomotopyOperator, ← mp.integral_comp emb]
  simp only [p]
  have iF : Integrable (fun z : I × G => l (HomotopyMatrixDensity S Ψ se z) (g (se (wz S z)))) (volume.prod μ) :=
    Continuous.integrable_of_hasCompactSupport (cz l (continuous_homotopyMatrixDensity h e hc) (cg.comp (c_s h e hc)))
      (cs_Z cs fun z c => by simp [HomotopyMatrixDensity, PP_eq_zero_of_eq_zero c])
  exact (Bf.comp (lC l (Lam (S.adp k)))).integral_comp_comm iF
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
