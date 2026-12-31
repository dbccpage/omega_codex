import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {A B n : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n]
def c2d (r D : Matrix n n A) : Matrix n n (DualNumber A) := .of fun k l => ⟨r k l, D k l⟩
omit [CommRing A] [Fintype n] [DecidableEq n] in
@[simp] theorem dualPairMatrix_fst (r D : Matrix n n A) (k l) : (c2d r D k l).fst = r k l := rfl
omit [CommRing A] [Fintype n] [DecidableEq n] in
@[simp] theorem dualPairMatrix_snd (r D : Matrix n n A) (k l) : (c2d r D k l).snd = D k l := rfl
omit [DecidableEq n] in
theorem dualPairMatrix_mul (r D r' D' : Matrix n n A) : c2d r D * c2d r' D' = c2d (r * r') (r * D' + D * r') := by
  ext k l <;> simp [mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]
omit [Fintype n] in
theorem dualPairMatrix_one_zero : c2d (1 : Matrix n n A) 0 = 1 := by
  ext k l <;> by_cases h : k = l <;> simp [one_apply, h]
theorem c2_conj (N : ℕ) (P Q a u : Matrix n n A) (h : Q * P = 1) : fq N (P * a * Q) (P * u * Q) = fq N a u := by
  have h' : ∀ x : Matrix n n A, Q * (P * x) = x := fun x => by rw [← mul_assoc, h, one_mul]
  have : ∀ N, (fun t => ⁅P * a * Q, t⁆)^[N] (P * u * Q) = P * (fun t => ⁅a, t⁆)^[N] u * Q := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [Ring.lie_def, mul_assoc, h', mul_sub, sub_mul]
  unfold fq
  rw [this]
  simp only [mul_assoc, h']
  rw [trace_mul_comm]
  simp only [mul_assoc, h, mul_one]
theorem c2_gauge (N : ℕ) (Z a w u v : Matrix n n A) :
    fq N (c2d a (w - (Z * a - a * Z))) (c2d u (v - (Z * u - u * Z))) = fq N (c2d a w) (c2d u v) := by
  rw [← c2_conj N (c2d 1 (-Z)) (c2d 1 Z) (c2d a w) (c2d u v) (by simp [dualPairMatrix_mul, dualPairMatrix_one_zero])]
  simp only [dualPairMatrix_mul, one_mul, mul_one]
  congr 2 <;> noncomm_ring
theorem c2_tr (N : ℕ) (hN : 1 ≤ N) (a u : Matrix n n A) (c c' : A) : fq N (a - scalar n c) (u - scalar n c') = fq N a u := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have k : ∀ (x : Matrix n n A) c, x * scalar n c = scalar n c * x := fun x c => (scalar_commute c (fun _ => mul_comm _ _) x).eq.symm
  have e : (fun t : Matrix n n A => ⁅a - scalar n c, t⁆) = fun t => ⁅a, t⁆ := by
    ext1 t
    simp only [Ring.lie_def, mul_sub, sub_mul, k]
    abel
  have e2 : ⁅a, u - scalar n c'⁆ = ⁅a, u⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul, k]
    abel
  unfold fq
  rw [e, Function.iterate_succ_apply, e2, ← Function.iterate_succ_apply (fun t => ⁅a, t⁆) N u, mul_sub, trace_sub, sub_eq_self,
    Function.iterate_succ_apply', Ring.lie_def, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, k, sub_self]
theorem c2_diag (N : ℕ) (b : n → A) (u : Matrix n n A) : fq N (diagonal b) u = ∑ i, ∑ j, (b i - b j) ^ N * (u i j * u j i) := by
  have : ∀ N i j, ((fun t => ⁅diagonal b, t⁆)^[N] u) i j = (b i - b j) ^ N * u i j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro i j
      rw [Function.iterate_succ_apply']
      simp only [Ring.lie_def] at ih ⊢
      rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, ih]
      ring
  simp only [fq, trace, diag_apply, mul_apply, this, mul_assoc]
theorem c2_map (f : A →+* B) (N : ℕ) (a u : Matrix n n A) : f (fq N a u) = fq N (a.map f) (u.map f) := by
  have : ∀ N, f.mapMatrix ((fun t => ⁅a, t⁆)^[N] u) = (fun t => ⁅f.mapMatrix a, t⁆)^[N] (f.mapMatrix u) := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp only [Ring.lie_def, map_sub, map_mul]
  have k := this N
  simp only [RingHom.mapMatrix_apply] at k
  unfold fq
  rw [← k, ← Matrix.map_mul, AddMonoidHom.map_trace]
end
section
variable {C A n : Type} [Field C] [CharZero C] [CommRing A] [Algebra C A] [Fintype n] [DecidableEq n]
theorem c2_der (φ : A →ₗ[C] C) (N : ℕ) (a w u v : Matrix n n A) (h : ∀ s : C, φ (fq N (a + s • w) (u + s • v)) = 0) :
    φ (fq N (c2d a w) (c2d u v)).snd = 0 := by
  let L (a w : Matrix n n A) : Matrix n n A[X] := of fun i j => Polynomial.C (a i j) + Polynomial.C (w i j) * X
  let q := fq N (L a w) (L u v)
  have h1 : ∀ s : C, q.eval (algebraMap C A s) = fq N (a + s • w) (u + s • v) := fun s => by
    have := c2_map (evalRingHom (algebraMap C A s)) N (L a w) (L u v)
    rw [coe_evalRingHom] at this
    rw [this]
    congr 1 <;> ext i j <;> simp only [L, map_apply, of_apply, eval_add, eval_mul, eval_C, eval_X, Matrix.add_apply, Matrix.smul_apply] <;>
      rw [Algebra.smul_def, mul_comm]
  have h2 : aeval (DualNumber.eps : DualNumber A) q = fq N (c2d a w) (c2d u v) := by
    have := c2_map (aeval (R := A) (DualNumber.eps : DualNumber A)).toRingHom N (L a w) (L u v)
    refine this.trans ?_
    congr 1 <;> ext i j <;> simp [L, TrivSqZeroExt.algebraMap_eq_inl]
  have h3 : ∀ q : A[X], (aeval (DualNumber.eps : DualNumber A) q).snd = q.coeff 1 := fun q => by
    have := Polynomial.aeval_add_of_sq_eq_zero q 0 (DualNumber.eps : DualNumber A) (by simp [sq])
    rw [zero_add] at this
    rw [this]
    simp [← coeff_zero_eq_aeval_zero', TrivSqZeroExt.algebraMap_eq_inl, coeff_derivative]
  rw [← h2, h3]
  let r : C[X] := ∑ i ∈ Finset.range (q.natDegree + 2), monomial i (φ (q.coeff i))
  have h4 : r = 0 := Polynomial.funext fun s => by
    rw [eval_zero, ← h s, ← h1, eval_eq_sum_range' (n := q.natDegree + 2) (p := q) (by omega), map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, ← map_pow, mul_comm (q.coeff i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have := congrArg (coeff · 1) h4
  simpa [r, coeff_monomial] using this
omit [CharZero C] in
open Classical in
theorem vandermonde_fiber_sum_eq_zero_of_power_sums_eq_zero {ι : Type} [Fintype ι] (lam x y : ι → C) (l₀ : ℕ) (h : ∀ l > l₀, ∑ i, (x i + l * y i) * lam i ^ l = 0) (μ : C) (hμ : μ ≠ 0) :
    ∑ i with lam i = μ, x i = 0 ∧ ∑ i with lam i = μ, y i = 0 := by
  let L (q : C[X]) : C := ∑ i, (x i * q.eval (lam i) + y i * lam i * q.derivative.eval (lam i))
  have h1 : ∀ q, L (X ^ (l₀ + 1) * q) = 0 := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [L] at hp hq ⊢
      rw [← add_zero (0 : C)]
      nth_rw 1 [← hp]
      rw [← hq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_add, map_add, eval_add]
      ring
    | monomial k c =>
      have := congrArg (c * ·) (h (k + l₀ + 1) (by omega))
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this, X_pow_mul_monomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [derivative_monomial, eval_monomial, ← add_assoc, Nat.add_sub_cancel]
      ring
  let r : C[X] := ∏ i with lam i ≠ μ, (X - Polynomial.C (lam i))
  have r0 : ∀ i, lam i ≠ μ → r.eval (lam i) = 0 := fun i hi => by
    rw [eval_prod]
    exact Finset.prod_eq_zero (i := i) (by simpa using hi) (by simp)
  have r1 : r.eval μ ≠ 0 := by
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa [sub_eq_zero, eq_comm] using hi
  have h2 : ∀ q, L (q * (r * r)) = (∑ i with lam i = μ, x i) * (q * (r * r)).eval μ +
      (∑ i with lam i = μ, y i) * (μ * (q * (r * r)).derivative.eval μ) := fun q => by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [hi]; ring
    · simp [r0 i hi]
  have h3 := h2 (X ^ (l₀ + 1) * (X - Polynomial.C μ))
  rw [mul_assoc, h1, ← mul_assoc, mul_right_comm, derivative_mul] at h3
  have hy : ∑ i with lam i = μ, y i = 0 := by simpa [hμ, r1] using h3
  have h4 := h2 (X ^ (l₀ + 1))
  rw [h1, hy] at h4
  exact ⟨by simpa [hμ, r1] using h4, hy⟩
def c2g (m : ℕ) (a : n → C) : Prop := ∀ i j, i ≠ j → a i ≠ a j ∧ ∀ k l, (a i - a j) ^ m = (a k - a l) ^ m → s(i, j) = s(k, l)
omit [CharZero C] in
theorem c2_pair {m : ℕ} (m2 : Even m) {a : n → C} (ha : c2g m a) (x y : n → n → C) (l₀ : ℕ)
    (h : ∀ l > l₀, ∑ i, ∑ j, (x i j + l * y i j) * ((a i - a j) ^ m) ^ l = 0) (i j : n) (ij : i ≠ j) : x i j + x j i = 0 ∧ y i j + y j i = 0 := by
  classical
  have := vandermonde_fiber_sum_eq_zero_of_power_sums_eq_zero (fun z : n × n => (a z.1 - a z.2) ^ m) (fun z => x z.1 z.2) (fun z => y z.1 z.2) l₀
    (fun l hl => by rw [Fintype.sum_prod_type]; exact h l hl) ((a i - a j) ^ m) (pow_ne_zero _ (sub_ne_zero.2 (ha i j ij).1))
  have e : ∀ [DecidablePred fun z : n × n => (a z.1 - a z.2) ^ m = (a i - a j) ^ m],
      (Finset.univ.filter fun z : n × n => (a z.1 - a z.2) ^ m = (a i - a j) ^ m) = {(i, j), (j, i)} := by
    intro _
    ext ⟨k, l⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      simpa using ((ha i j ij).2 k l h.symm).symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · rw [← m2.neg_pow, neg_sub]
  rw [e, Finset.sum_pair (by simp [ij]), Finset.sum_pair (by simp [ij])] at this
  exact this
def c2z (a : n → C) (w : Matrix n n A) : Matrix n n A := of fun i j => (a j - a i)⁻¹ • w i j
omit [CharZero C] in
theorem sub_commutator_diagonal_eq_diagonal {m : ℕ} {a : n → C} (ha : c2g m a) (w : Matrix n n A) :
    w - (c2z a w * diagonal (fun i => algebraMap C A (a i)) - diagonal (fun i => algebraMap C A (a i)) * c2z a w) = diagonal fun i => w i i := by
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm, ← sub_mul, ← map_sub, ← Algebra.smul_def, c2z, of_apply, smul_smul]
  by_cases h : i = j
  · simp [h]
  · rw [mul_inv_cancel₀ (sub_ne_zero.2 (ha i j h).1.symm)]
    simp [h]
theorem c2_key (φ : A →ₗ[C] C) {m : ℕ} (m1 : 1 ≤ m) (m2 : Even m) {a : n → C} (ha : c2g m a) (w u v : Matrix n n A) (l₀ : ℕ)
    (h : ∀ l > l₀, φ (fq (m * l) (c2d (diagonal fun i => algebraMap C A (a i)) w) (c2d u v)).snd = 0) (i j : n) (ij : i ≠ j) :
    φ ((w i i - w j j) * (u i j * u j i)) = 0 ∧
      φ (u i j * (v - (c2z a w * u - u * c2z a w)) j i + (v - (c2z a w * u - u * c2z a w)) i j * u j i) = 0 := by
  simp only [← c2_gauge _ (c2z a w) _ w, sub_commutator_diagonal_eq_diagonal ha] at h
  generalize v - (c2z a w * u - u * c2z a w) = v at h ⊢
  have e : c2d (diagonal fun i => algebraMap C A (a i)) (diagonal fun i => w i i) = diagonal fun i => (.inl (algebraMap C A (a i)) + .inr (w i i) : DualNumber A) := by
    ext k l <;> by_cases h : k = l <;> simp [h]
  have := c2_pair m2 ha (fun i j => φ (u i j * v j i + v i j * u j i)) (fun i j => m * (a i - a j)⁻¹ * φ ((w i i - w j j) * (u i j * u j i))) l₀
    (fun l hl => by
      rw [← h l hl, e, c2_diag]
      simp only [TrivSqZeroExt.snd_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m * l from Nat.mul_pos m1 (by omega))
      have hN' : (m : C) * l = N + 1 := by exact_mod_cast hN
      rw [← pow_mul, hN]
      by_cases ij : i = j
      · simp [ij]
      have hd := sub_ne_zero.2 (ha i j ij).1
      have : (((.inl (algebraMap C A (a i)) + .inr (w i i) : DualNumber A) - (.inl (algebraMap C A (a j)) + .inr (w j j))) ^ (N + 1) * (c2d u v i j * c2d u v j i)).snd =
          (a i - a j) ^ (N + 1) • (u i j * v j i + v i j * u j i) + ((N + 1) * (a i - a j) ^ N) • ((w i i - w j j) * (u i j * u j i)) := by
        simp [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
        ring
      rw [this, map_add φ (_ • _), map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hN', pow_succ]
      field_simp) i j ij
  have hd := sub_ne_zero.2 (ha i j ij).1
  have hm : (m : C) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨t1, t2⟩ := this
  rw [show u j i * v i j + v j i * u i j = u i j * v j i + v i j * u j i by ring, add_self_eq_zero] at t1
  rw [show (w j j - w i i) * (u j i * u i j) = -((w i i - w j j) * (u i j * u j i)) by ring, ← neg_sub (a i), map_neg, inv_neg, mul_neg, mul_neg, neg_mul, neg_neg,
    add_self_eq_zero] at t2
  exact ⟨by simpa [hd, hm] using t2, t1⟩
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
