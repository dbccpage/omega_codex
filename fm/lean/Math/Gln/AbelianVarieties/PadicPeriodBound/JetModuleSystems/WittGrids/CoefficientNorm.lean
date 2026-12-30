import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.TeichmullerLifts

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {R τ : Type} [CommRing R] (N : RingSeminorm R)

theorem coeffNorm_sum_le₂ {ι : Type} (s : Finset ι) (x : ι → R) : N (∑ i ∈ s, x i) ≤ ∑ i ∈ s, N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    linarith [map_add_le_add N (x i) (∑ i ∈ s, x i)]
theorem coeffNorm_mul_le₂ {x y : R} {a b : ℝ} (hx : N x ≤ a) (hy : N y ≤ b) : N (x * y) ≤ a * b :=
  (map_mul_le_mul N x y).trans (mul_le_mul hx hy (apply_nonneg N y) ((apply_nonneg N x).trans hx))
theorem coeffNorm_sub_le (x y : R) : N (x - y) ≤ N x + N y := by
  rw [sub_eq_add_neg, ← map_neg_eq_map N y]; exact map_add_le_add N _ _
theorem coeffNorm_pow_le₂ (h1 : N 1 ≤ 1) {x : R} {a : ℝ} (hx : N x ≤ a) (n : ℕ) : N (x ^ n) ≤ a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact h1
  | succ n ih => rw [pow_succ, pow_succ]; exact coeffNorm_mul_le₂ N ih hx
theorem seminorm_prod_le_prod (h1 : N 1 ≤ 1) {ι : Type} (s : Finset ι) {x : ι → R} {a : ι → ℝ} (hx : ∀ i ∈ s, N (x i) ≤ a i) :
    N (∏ i ∈ s, x i) ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact coeffNorm_mul_le₂ N (hx i (by simp)) (ih fun j hj => hx j (by simp [hj]))
theorem seminorm_natCast_le (h1 : N 1 ≤ 1) (n : ℕ) : N n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; linarith [map_add_le_add N (n : R) 1]
theorem sn_mono (h1 : N 1 ≤ 1) (z : τ → R) (v : τ → ℕ) (K : ℝ) (hz : ∀ x, N (z x) ≤ K ^ v x) (m : τ →₀ ℕ) :
    N (m.prod fun i k => z i ^ k) ≤ K ^ Finsupp.weight v m := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine seminorm_prod_le_prod N h1 _ fun i _ => ?_
  rw [smul_eq_mul, mul_comm, pow_mul]
  exact coeffNorm_pow_le₂ N h1 (hz i) _

theorem geo (i : ℕ) : ∑ j ∈ Finset.range i, (q : ℝ) ^ j + 1 ≤ q ^ i := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.out.two_le
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ q) i]
theorem seminorm_lower_witt_terms_le (h1 : N 1 ≤ 1) (y : ℕ → R) (K : ℝ) (i : ℕ) (hy : ∀ j < i, N (y j) ≤ K ^ q ^ j) :
    N (∑ j ∈ Finset.range i, (q : R) ^ j * y j ^ q ^ (i - j)) ≤ (∑ j ∈ Finset.range i, (q : ℝ) ^ j) * K ^ q ^ i := by
  rw [Finset.sum_mul]
  refine (coeffNorm_sum_le₂ N _ _).trans (Finset.sum_le_sum fun j hj => coeffNorm_mul_le₂ N (coeffNorm_pow_le₂ N h1 (seminorm_natCast_le N h1 q) j) ?_)
  have hj := Finset.mem_range.1 hj
  have := coeffNorm_pow_le₂ N h1 (hy j hj) (q ^ (i - j))
  rwa [← pow_mul, ← pow_add, Nat.add_sub_cancel' hj.le] at this
theorem seminorm_ghostComponent_le (h1 : N 1 ≤ 1) (x : WittVector q R) (hx : ∀ j, N (x.coeff j) ≤ 1) (l : ℕ) : N (ghostComponent l x) ≤ q ^ q ^ l := by
  have a := seminorm_lower_witt_terms_le (q := q) N h1 x.coeff 1 l fun j _ => by rw [one_pow]; exact hx j
  have b := coeffNorm_mul_le₂ N (coeffNorm_pow_le₂ N h1 (seminorm_natCast_le N h1 q) l) (hx l)
  have c := geo (q := q) (l + 1)
  have e : (q : ℝ) ^ (l + 1) ≤ q ^ q ^ l :=
    pow_le_pow_right₀ (by exact_mod_cast hq.out.one_le) (Nat.lt_pow_self hq.out.one_lt)
  rw [Finset.sum_range_succ] at c
  rw [one_pow] at a
  rw [gh_eq]
  exact (map_add_le_add N _ _).trans (by linarith)
theorem seminorm_coeff_le_of_ghostComponent_le (h1 : N 1 ≤ 1) (h2 : ∀ y, N (q * y) = q * N y) (x : WittVector q R) (K : ℝ)
    (hx : ∀ l < w, N (ghostComponent l x) ≤ K ^ q ^ l) (i : ℕ) : i < w → N (x.coeff i) ≤ K ^ q ^ i := by
  have hp : ∀ (k : ℕ) y, N ((q : R) ^ k * y) = q ^ k * N y := fun k y => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, h2, ih]; ring
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have a := seminorm_lower_witt_terms_le (q := q) N h1 x.coeff K i fun j hj => ih j hj (hj.trans hi)
    have b := hx i hi
    have c := geo (q := q) i
    have e := coeffNorm_sub_le N (ghostComponent i x) (∑ j ∈ Finset.range i, (q : R) ^ j * x.coeff j ^ q ^ (i - j))
    have f : 0 ≤ K ^ q ^ i := (apply_nonneg N _).trans b
    have g : (0 : ℝ) < q ^ i := pow_pos (by exact_mod_cast hq.out.pos) _
    nth_rw 1 [gh_eq] at e
    rw [add_sub_cancel_left, hp] at e
    refine le_of_mul_le_mul_left ?_ g
    nlinarith [mul_le_mul_of_nonneg_right c f]

theorem n1_eq (p : MvPolynomial τ R) {s : Finset (τ →₀ ℕ)} (h : p.support ⊆ s) : n1 N p = ∑ m ∈ s, N (p.coeff m) :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm, map_zero]
theorem n1_add (p p' : MvPolynomial τ R) : n1 N (p + p') ≤ n1 N p + n1 N p' := by
  classical
  rw [n1_eq N _ support_add, n1_eq N p Finset.subset_union_left, n1_eq N p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact map_add_le_add N _ _
theorem n1_sum {ι : Type} (s : Finset ι) (x : ι → MvPolynomial τ R) : n1 N (∑ i ∈ s, x i) ≤ ∑ i ∈ s, n1 N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n1]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    linarith [n1_add N (x i) (∑ i ∈ s, x i)]
theorem coeffL1_monomial (m : τ →₀ ℕ) (a : R) : n1 N (monomial m a) = N a := by
  classical
  rw [n1_eq N _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]
variable (τ) in
def coeffL1Seminorm : RingSeminorm (MvPolynomial τ R) where
  toFun := n1 N
  map_zero' := by simp [n1]
  add_le' := n1_add N
  neg' := fun p => by simp [n1]
  mul_le' := fun p p' => by
    change n1 N (p * p') ≤ n1 N p * n1 N p'
    nth_rw 1 [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum, n1, n1, n1, Finset.sum_mul_sum]
    refine (n1_sum N _ _).trans (Finset.sum_le_sum fun m _ => (n1_sum N _ _).trans (Finset.sum_le_sum fun m' _ => ?_))
    rw [monomial_mul, coeffL1_monomial]
    exact map_mul_le_mul N _ _
theorem coeffL1Seminorm_C (a : R) : coeffL1Seminorm τ N (C a) = N a := coeffL1_monomial N 0 a
theorem coeffL1Seminorm_one : coeffL1Seminorm τ N 1 = N 1 := coeffL1_monomial N 0 1
theorem coeffL1Seminorm_X (i : τ) : coeffL1Seminorm τ N (X i) = N 1 := coeffL1_monomial N _ 1
theorem coeffL1Seminorm_natCast_mul (h2 : ∀ y, N (q * y) = q * N y) (p : MvPolynomial τ R) : coeffL1Seminorm τ N (q * p) = q * coeffL1Seminorm τ N p := by
  change n1 N _ = q * n1 N p
  rw [← map_natCast (C : R →+* MvPolynomial τ R), n1_eq N _ (s := p.support), n1, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun m _ => by rw [coeff_C_mul, h2]
  · intro m hm
    rw [mem_support_iff] at hm ⊢
    exact fun e => hm (by rw [coeff_C_mul, e, mul_zero])
end MumfordTateTateForms.AW
