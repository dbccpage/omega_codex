import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Polynomial Finset
variable {p : ℕ} [Fact p.Prime]
section
variable {V V' : Type} [AddCommGroup V] [Module ℂ_[p] V] [TopologicalSpace V] [AddCommGroup V'] [Module ℂ_[p] V'] [TopologicalSpace V']
variable (p) in
def hasPrimePowerDerivative (u : ℕ → V) (y W : V) : Prop := Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ • (u j - y)) atTop (𝓝 W)
theorem prime_cast_padicComplex_ne_zero₂ : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem tendsto_prime_pow_padicComplex_zero : Tendsto (fun j : ℕ => (p : ℂ_[p]) ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
variable {u : ℕ → V} {y W : V}
theorem hasPrimePowerDerivative.lin (h : hasPrimePowerDerivative p u y W) (f : V →ₗ[ℂ_[p]] V') (c : Continuous f) : hasPrimePowerDerivative p (fun j => f (u j)) (f y) (f W) :=
  ((c.tendsto _).comp h).congr fun j => by simp
theorem hasPrimePowerDerivative.cst (y : V) : hasPrimePowerDerivative p (fun _ => y) y 0 := by simp [hasPrimePowerDerivative, tendsto_const_nhds]
theorem hasPrimePowerDerivative.mem (h : hasPrimePowerDerivative p u y W) (S : Submodule ℂ_[p] V) (c : IsClosed (S : Set V)) (m : ∀ j, u j - y ∈ S) : W ∈ S :=
  c.mem_of_tendsto h (.of_forall fun j => S.smul_mem _ (m j))
variable [IsTopologicalAddGroup V] [ContinuousSMul ℂ_[p] V]
theorem hasPrimePowerDerivative.tend (h : hasPrimePowerDerivative p u y W) : Tendsto u atTop (𝓝 y) := by
  have := ((tendsto_prime_pow_padicComplex_zero (p := p)).smul h).add_const y
  simp only [smul_inv_smul₀ (pow_ne_zero _ prime_cast_padicComplex_ne_zero₂), sub_add_cancel, zero_smul, zero_add] at this
  exact this
theorem hasPrimePowerDerivative.sum {n : ℕ} {u : ℕ → ℕ → V} {y W : ℕ → V} (c : ℕ → ℂ_[p]) (h : ∀ i, hasPrimePowerDerivative p (u i) (y i) (W i)) :
    hasPrimePowerDerivative p (fun j => ∑ i ∈ range n, c i • u i j) (∑ i ∈ range n, c i • y i) (∑ i ∈ range n, c i • W i) :=
  (tendsto_finsetSum _ fun i _ => (h i).const_smul (c i)).congr fun j => by
    rw [← sum_sub_distrib, smul_sum]; exact sum_congr rfl fun i _ => by rw [smul_comm, smul_sub (c i)]
end
theorem choose_succ_mul_succ_cast (N i : ℕ) : (N.choose (i + 1) : ℂ_[p]) * (i + 1) = N.choose i * (N - i) := by
  rcases le_or_gt i N with h | h
  · exact_mod_cast congrArg (Nat.cast : ℕ → ℂ_[p]) (Nat.choose_succ_right_eq N i)
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans i.lt_succ_self)]
theorem tendsto_inv_pow_mul_choose_prime_pow (i : ℕ) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * ((p ^ k).choose (i + 1) : ℂ_[p])) atTop (𝓝 ((-1) ^ i / (i + 1))) := by
  induction i with
  | zero => simp [inv_mul_cancel₀ (pow_ne_zero _ (prime_cast_padicComplex_ne_zero₂ (p := p)))]
  | succ i h =>
    have a : (i + 1 : ℂ_[p]) ≠ 0 := Nat.cast_add_one_ne_zero i
    have b : (i + 1 + 1 : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := ℂ_[p]) (i + 1)
    have := (h.mul ((tendsto_prime_pow_padicComplex_zero (p := p)).sub_const (i + 1))).div_const (i + 1 + 1)
    convert this using 2 with k
    · have := choose_succ_mul_succ_cast (p := p) (p ^ k) (i + 1)
      push_cast at this
      rw [eq_div_iff b, mul_assoc, this, mul_assoc]
    · push_cast; field_simp; ring
variable {A : Type} [Ring A] [Algebra ℂ_[p] A]
variable (p) in
def unipotentLog₂ (n : ℕ) (a : A) : A := ∑ i ∈ range n, ((-1) ^ i / (i + 1) : ℂ_[p]) • (a - 1) ^ (i + 1)
theorem pow_eq_sum_choose_smul_sub_one_pow {a : A} {n : ℕ} (h : (a - 1) ^ n = 0) (N : ℕ) : a ^ N = ∑ i ∈ range n, (N.choose i : ℂ_[p]) • (a - 1) ^ i := by
  have := (Commute.one_right (a - 1)).add_pow N
  rw [sub_add_cancel] at this
  rw [this, sum_subset (range_mono (le_add_right le_rfl : N + 1 ≤ N + 1 + n)) fun i _ m => by simp [Nat.choose_eq_zero_of_lt (by simpa using m : N < i)],
    sum_subset (range_mono (le_add_left le_rfl : n ≤ N + 1 + n)) fun i _ m => by simp [pow_eq_zero_of_le (by simpa using m) h]]
  exact sum_congr rfl fun i _ => by rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, (Nat.cast_commute _ _).eq]
theorem pow_sub_one_eq_sum_choose_smul {a : A} {n : ℕ} (h : (a - 1) ^ n = 0) (N : ℕ) : a ^ N - 1 = ∑ i ∈ range n, (N.choose (i + 1) : ℂ_[p]) • (a - 1) ^ (i + 1) := by
  rw [pow_eq_sum_choose_smul_sub_one_pow (p := p) (pow_eq_zero_of_le n.le_succ h), sum_range_succ']; simp
theorem sub_one_mem_of_unipotentLog_mem {a : A} {n : ℕ} (h : (a - 1) ^ n = 0) (S : Submodule ℂ_[p] A) (mu : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (m : unipotentLog₂ p (n + 1) a ∈ S) : a - 1 ∈ S := by
  let w : ℂ_[p][X] := ∑ i ∈ range (n + 1), ((-1) ^ i / (i + 1) : ℂ_[p]) • X ^ i
  have e : unipotentLog₂ p (n + 1) a = aeval (a - 1) (X * w) := by simp [w, unipotentLog₂, mul_sum, pow_succ']
  have w0 : w.eval 0 = 1 := by simp [w, eval_finsetSum, sum_range_succ']
  have pw : ∀ i, aeval (a - 1) ((X * w) ^ (i + 1)) ∈ S := fun i => by
    induction i with
    | zero => simpa [e] using m
    | succ i q => rw [pow_succ, map_mul]; exact mu _ q _ (e ▸ m)
  have : ∀ i ≤ n, ∀ c : ℂ_[p][X], aeval (a - 1) (X ^ (i + 1) * c) ∈ S := fun i l => by
    induction l using Nat.decreasingInduction with
    | self => intro c; simp [pow_succ, h]
    | of_succ i _ q =>
      intro c
      obtain ⟨d, hd⟩ : X ∣ c - c.eval 0 • w ^ (i + 1) := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp [w0]
      rw [show X ^ (i + 1) * c = X ^ (i + 1 + 1) * d + c.eval 0 • (X * w) ^ (i + 1) by rw [pow_succ _ (i + 1), mul_assoc, ← hd, mul_pow, mul_sub, mul_smul_comm, sub_add_cancel], map_add, map_smul]
      exact S.add_mem (q d) (S.smul_mem _ (pw i))
  simpa using this 0 n.zero_le 1
theorem exists_polynomial_unipotentLog_pow_mul {a : A} {n : ℕ} (h : (a - 1) ^ n = 0) (b : A) (f : A →ₗ[ℂ_[p]] ℂ_[p]) : ∃ q : ℂ_[p][X], ∀ t : ℕ, f (unipotentLog₂ p n (a ^ t * b)) = q.eval (t : ℂ_[p]) := by
  let E : A[X] →+* ℕ → A := RingHom.pi fun t => eval₂RingHom' (.id A) (t : A) fun x => (Nat.cast_commute t x).symm
  have E1 : ∀ q t, E q t = q.eval (t : A) := fun _ _ => rfl
  have c : ∀ x : A, (fun _ => x) ∈ E.range := fun x => ⟨C x, funext fun t => by simp [E1]⟩
  have s : ∀ (z : ℂ_[p]), ∀ F ∈ E.range, z • F ∈ E.range := fun z F m => by
    convert mul_mem (c (algebraMap _ _ z)) m using 1
    exact funext fun t => Algebra.smul_def _ _
  have g : (fun t => a ^ t) ∈ E.range := by
    convert sum_mem (t := range n) fun i _ => s (i.factorial : ℂ_[p])⁻¹ _ (mul_mem (E.mem_range_self (descPochhammer A i)) (c ((a - 1) ^ i))) using 1
    funext t
    rw [pow_eq_sum_choose_smul_sub_one_pow (p := p) h, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.mul_apply, E1, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul,
      Nat.cast_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero)]
  obtain ⟨Q, hQ⟩ : (fun t => unipotentLog₂ p n (a ^ t * b)) ∈ E.range := by
    convert sum_mem (t := range n) fun i _ => s ((-1) ^ i / (i + 1) : ℂ_[p]) _ (pow_mem (sub_mem (mul_mem g (c b)) (one_mem _)) (i + 1)) using 1
    funext t
    rw [unipotentLog₂, Finset.sum_apply]; rfl
  simp only [← congrFun hQ, E1]
  clear hQ
  induction Q using Polynomial.induction_on' with
  | add x y u v => obtain ⟨u, hu⟩ := u; obtain ⟨v, hv⟩ := v; exact ⟨u + v, fun t => by rw [eval_add, map_add, hu, hv, eval_add]⟩
  | monomial i x => exact ⟨monomial i (f x), fun t => by
      rw [eval_monomial, eval_monomial, ← Nat.cast_pow, ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul', Nat.cast_pow]⟩
variable [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℂ_[p] A] {u v : ℕ → A} {a y z W X : A}
theorem hasPrimePowerDerivative.mul (h : hasPrimePowerDerivative p u y W) (k : hasPrimePowerDerivative p v z X) : hasPrimePowerDerivative p (fun j => u j * v j) (y * z) (W * z + y * X) :=
  ((Tendsto.mul h k.tend).add (Tendsto.const_mul y k)).congr fun j => by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]; congr 1; noncomm_ring
theorem hasPrimePowerDerivative.pow (h : hasPrimePowerDerivative p u 1 W) (N : ℕ) : hasPrimePowerDerivative p (fun j => u j ^ N) 1 ((N : ℂ_[p]) • W) := by
  induction N with
  | zero => simpa using hasPrimePowerDerivative.cst (p := p) (1 : A)
  | succ N q => simpa [pow_succ, add_smul] using q.mul h
theorem hasPrimePowerDerivative.pw (h : hasPrimePowerDerivative p (a ^ p ^ ·) 1 W) (N : ℕ) : hasPrimePowerDerivative p ((a ^ N) ^ p ^ ·) 1 ((N : ℂ_[p]) • W) := by
  simpa only [← pow_mul, mul_comm N] using h.pow N
theorem hasPrimePowerDerivative_unipotentLog {n : ℕ} (h : (a - 1) ^ n = 0) : hasPrimePowerDerivative p (a ^ p ^ ·) 1 (unipotentLog₂ p n a) :=
  (tendsto_finsetSum _ fun i _ => (tendsto_inv_pow_mul_choose_prime_pow i).smul_const _).congr fun k => by
    simp only [pow_sub_one_eq_sum_choose_smul (p := p) h, smul_sum, smul_smul]
variable [T2Space A]
omit [IsTopologicalRing A] [ContinuousSMul ℂ_[p] A] in
theorem hasPrimePowerDerivative.lm (h : hasPrimePowerDerivative p (a ^ p ^ ·) 1 W) : lm p a = W := h.limUnder_eq
theorem hasPrimePowerDerivative.fin (h : hasPrimePowerDerivative p (a ^ p ^ ·) 1 W) {N : ℕ} (n : N ≠ 0) (e : a ^ N = 1) : W = 0 := by
  have := h.pw N
  simp only [e, one_pow] at this
  exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n)).1 (tendsto_nhds_unique this (hasPrimePowerDerivative.cst 1))
theorem hasPrimePowerDerivative_polynomial_eval (q : ℂ_[p][X]) (t : ℂ_[p]) : hasPrimePowerDerivative p (fun j => q.eval (t + p ^ j)) (q.eval t) (q.derivative.eval t) :=
  (q.hasDerivAt t).tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_prime_pow_padicComplex_zero, .of_forall fun _ => pow_ne_zero _ prime_cast_padicComplex_ne_zero₂⟩)
theorem form_unipotentLog_mul_eq {G : Type} [Group G] (r : G →* A) (D : Subgroup G) {n : ℕ} (h : ∀ d ∈ D, (r d - 1) ^ n = 0) {a : G} (m : a ∈ D) (f : A →ₗ[ℂ_[p]] ℂ_[p]) (c : Continuous f)
    (k : ∀ y ∈ D, f (r y * unipotentLog₂ p n (r a) * r y⁻¹) = 0) {b : G} (o : b ∈ D) : f (unipotentLog₂ p n (r (a * b))) = f (unipotentLog₂ p n (r b)) := by
  have H : ∀ y ∈ D, hasPrimePowerDerivative p (fun j => f (unipotentLog₂ p n (r a ^ p ^ j * r y))) (f (unipotentLog₂ p n (r y))) 0 := fun y hy => by
    have u : hasPrimePowerDerivative p (fun j => r a ^ p ^ j * r y) (r y) (unipotentLog₂ p n (r a) * r y) := by simpa using (hasPrimePowerDerivative_unipotentLog (h a m)).mul (hasPrimePowerDerivative.cst (r y))
    have u' : hasPrimePowerDerivative p (fun j => r a ^ p ^ j * r y - 1) (r y - 1) (unipotentLog₂ p n (r a) * r y) := by simpa [hasPrimePowerDerivative] using u
    have : ∀ i, ∃ W, hasPrimePowerDerivative p (fun j => (r a ^ p ^ j * r y - 1) ^ (i + 1)) ((r y - 1) ^ (i + 1)) W := fun i => by
      induction i with
      | zero => exact ⟨_, by simpa using u'⟩
      | succ i q => exact q.elim fun W q => ⟨_, by simpa only [pow_succ _ (i + 1)] using q.mul u'⟩
    choose B hB using this
    have : ∀ N, ∃ W, f W = 0 ∧ hasPrimePowerDerivative p (fun j => (r a ^ p ^ j * r y) ^ N) (r y ^ N) (W * r y ^ N) := fun N => by
      induction N with
      | zero => exact ⟨0, map_zero f, by simpa using hasPrimePowerDerivative.cst (p := p) (1 : A)⟩
      | succ N q =>
        obtain ⟨W, w, q⟩ := q
        refine ⟨W + r (y ^ N) * unipotentLog₂ p n (r a) * r (y ^ N)⁻¹, by rw [map_add, w, k _ (pow_mem hy N), add_zero], ?_⟩
        convert q.mul u using 1
        · simp only [pow_succ]
        · rw [pow_succ]
        · rw [add_mul, pow_succ, mul_assoc W, mul_assoc _ (r _), ← map_pow, ← map_mul, ← map_mul, inv_mul_cancel_left, mul_assoc]
    choose W w hW using this
    have e : ∀ N, W N = (∑ i ∈ range n, (N.choose (i + 1) : ℂ_[p]) • B i) * r y⁻¹ ^ N := fun N => by
      have := hasPrimePowerDerivative.sum (n := n) (fun i => (N.choose (i + 1) : ℂ_[p])) hB
      have d : ∀ j, (r a ^ p ^ j * r y - 1) ^ n = 0 := fun j => by simpa using h _ (mul_mem (pow_mem m (p ^ j)) hy)
      simp only [← pow_sub_one_eq_sum_choose_smul (d _), ← pow_sub_one_eq_sum_choose_smul (h y hy), hasPrimePowerDerivative, sub_sub_sub_cancel_right] at this
      rw [← tendsto_nhds_unique (hW N) this, mul_assoc, ← map_pow, ← map_pow, ← map_mul]; simp
    have t := (c.tendsto _).comp ((tendsto_finsetSum (range n) fun i _ => (tendsto_inv_pow_mul_choose_prime_pow (p := p) i).smul_const (B i)).mul (hasPrimePowerDerivative_unipotentLog (p := p) (h _ (inv_mem hy))).tend)
    have z := tendsto_nhds_unique t (tendsto_const_nhds.congr fun k => (by
      have := congrArg (((p : ℂ_[p]) ^ k)⁻¹ • ·) (w (p ^ k))
      simp only [e, ← map_smul, smul_zero, ← smul_mul_assoc, smul_sum, smul_smul] at this
      exact this.symm : (0 : ℂ_[p]) = _))
    rw [mul_one] at z
    exact z ▸ (hasPrimePowerDerivative.sum _ hB).lin f c
  obtain ⟨q, hq⟩ := exists_polynomial_unipotentLog_pow_mul (h a m) (r b) f
  have : derivative q = 0 := eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ_[p]))).mono (by
    rintro _ ⟨t, rfl⟩
    have := H _ (mul_mem (pow_mem m t) o)
    simp only [map_mul, map_pow, ← mul_assoc, ← pow_add, hq, add_comm (p ^ _), Nat.cast_add, Nat.cast_pow] at this
    exact tendsto_nhds_unique (hasPrimePowerDerivative_polynomial_eval q t) this))
  have a1 := hq 1
  have a0 := hq 0
  rw [eq_C_of_derivative_eq_zero this, eval_C] at a1 a0
  rw [map_mul]
  simpa using a1.trans a0.symm
end ProPGrothendieck.SO.F
