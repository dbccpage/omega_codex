import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm

noncomputable section
namespace ArtinSoluble.P.Line
open Filter Topology Polynomial IsUltrametricDist Log
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def O : Subring (Qp p) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (norm_add_le_max _ _).trans (max_le a b)
  mul_mem' a b := (norm_mul_le_of_le a b).trans (mul_one _).le

variable (p) in
def IntegralPolynomialLimits : Subring (O p → Qp p) := (RingHom.pi fun s => (O p).subtype.comp (evalRingHom s)).range.topologicalClosure

theorem norm_dvd {a b : O p} : a ∣ b → ‖b.1‖ ≤ ‖a.1‖ := by
  rintro ⟨c, rfl⟩; exact (norm_mul_le_of_le le_rfl c.2).trans (mul_one _).le

theorem exists_comb {N : ℕ} {t : Fin N → O p} (inj : t.Injective) :
    ∃ l : Fin N → Qp p, ∀ f ∈ IntegralPolynomialLimits p, ‖f 0 - ∑ k, l k * f (t k)‖ ≤ ∏ k, ‖(t k).1‖ := by
  refine ⟨fun k => (Lagrange.basis .univ (fun k => (t k).1) k).eval 0, ?_⟩
  have cl (l : Fin N → Qp p) (r : ℝ) : IsClosed {f : O p → Qp p | ‖f 0 - ∑ k, l k * f (t k)‖ ≤ r} := isClosed_le (by fun_prop) continuous_const
  refine closure_minimal ?_ (cl _ _)
  rintro _ ⟨P, rfl⟩
  obtain ⟨R, Q, d, rfl⟩ : ∃ R Q, R.degree < (Lagrange.nodal .univ t).degree ∧ R + Lagrange.nodal .univ t * Q = P :=
    ⟨_, _, degree_modByMonic_lt P Lagrange.nodal_monic, modByMonic_add_div _ _⟩
  have e := Lagrange.eq_interpolate_of_eval_eq (s := .univ) (v := fun k => (t k).1) (fun k => (R.eval (t k)).1) (f := R.map (O p).subtype)
    (Subtype.val_injective.comp inj).injOn (degree_map_le.trans_lt (d.trans_eq Lagrange.degree_nodal)) fun k _ => eval_map_apply (O p).subtype _
  replace e : (R.eval 0).1 = _ := (eval_map_apply (O p).subtype 0).symm.trans (congrArg (eval 0) e)
  refine le_of_eq_of_le (congrArg norm ?_) ((norm_dvd (dvd_mul_right ((Lagrange.nodal .univ t).eval 0) (Q.eval 0))).trans
    (by simp [Lagrange.eval_nodal]))
  simp [e, Lagrange.eval_nodal_at_node, eval_finset_sum, mul_comm]

theorem exists_pow (n : ℕ) : ∃ Q : (O p)[X], (1 + p ^ 2 * (X : (O p)[X])) ^ n = 1 + n * p ^ 2 * ((X : (O p)[X]) + p * Q) := by
  induction n using induction_on_primes with
  | zero | one => exact ⟨0, by simp⟩
  | prime_mul l n hl ih =>
    obtain ⟨Q, e⟩ := ih
    have : (l : O p) ∣ p := by
      obtain rfl | ne := eq_or_ne p l
      · rfl
      refine ⟨⟨p / l, ?_⟩, Subtype.ext (mul_div_cancel₀ (p : Qp p) (Nat.cast_ne_zero.2 hl.ne_zero)).symm⟩
      change ‖(p / l : Qp p)‖ ≤ 1
      rw [norm_div, ← map_natCast (algebraMap ℚ_[p] (Qp p)) l, norm_algebraMap',
        Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hl).2 ne), div_one]
      exact norm_p_lt.le
    obtain ⟨c, hc⟩ : (l : (O p)[X]) ∣ p := _root_.map_dvd Polynomial.C this
    obtain ⟨k, hk⟩ := sq_dvd_add_pow_sub_sub (n * p ^ 2 * ((X : (O p)[X]) + p * Q)) 1 l
    refine ⟨Q + c * n * ((X : (O p)[X]) + p * Q) ^ 2 * k, ?_⟩
    rw [sub_sub, sub_eq_iff_eq_add] at hk
    rw [pow_mul', e, hk, hc]; push_cast; ring

open ClassFieldsTheory.LA in
theorem exists_padicLogarithm_eq (x : O p) : ∃ e : O p, ‖e.1‖ = ‖x.1‖ ∧ ‖1 + p ^ 2 * e.1‖ = 1 ∧ padicLogarithm (1 + p ^ 2 * e.1) = p ^ 2 * x.1 := by
  obtain ⟨u, nr, e⟩ := exists_padicLog_eq₂ (p := p) (y := toPadicComplex₂ ((p : Qp p) ^ 2 * x.1)) (by
    rw [← map_natCast toPadicComplex₂, norm_toCp_eq, norm_toCp_eq]
    exact ((norm_mul_le_of_le le_rfl x.2).trans_eq (mul_one _)).trans_lt
      ((norm_pow (p : Qp p) 2).trans_lt (pow_lt_self_of_lt_one₀ norm_p_pos norm_p_lt one_lt_two)))
  obtain ⟨u, rfl⟩ := exists_toCp_eq_of_eventually_fixed (c := u) (mem_of_superset ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (p ^ 2 * x.1)).mem_nhds (one_mem _))
    fun g h => eq_of_padicLog_eq₂ (lt_of_eq_of_lt (by simpa using PadicHodge.norm_σC g (u - 1)) nr) nr (by rw [← sigmaC_lg_eq_lg_sigmaC nr, e, galois_toCp_comm]; exact congrArg _ h))
  replace e := toPadicComplex₂.injective ((toCp_padicLog_eq_lg nr).trans e)
  have p0 : (p : Qp p) ^ 2 ≠ 0 := by simp [hp.out.ne_zero]
  have n : ‖(u - 1) / p ^ 2‖ = ‖x.1‖ := by rw [norm_div, ← norm_padicLogarithm (nr_iff.1 nr), e, ← norm_div, mul_div_cancel_left₀ _ p0]
  refine ⟨⟨(u - 1) / p ^ 2, n.trans_le x.2⟩, n, ?_⟩
  simp only [mul_div_cancel₀ _ p0, add_sub_cancel]
  exact ⟨Log.norm_eq_one ((nr_iff.1 nr).trans norm_p_lt), e⟩

theorem exp_mem {c : O p} {e : O p → O p} (h1 : ∀ s, ‖1 + p ^ 2 * (e s).1‖ = 1) (h : ∀ s, padicLogarithm (1 + p ^ 2 * (e s).1) = p ^ 2 * (c * s).1) :
    (fun s => (e s).1) ∈ IntegralPolynomialLimits p := by
  have (Q : (O p)[X]) (j : ℕ) : ∃ P : (O p)[X], ∀ s, ‖(P.eval s - e s).1‖ ≤ max ‖(c * s - (e s + p * Q.eval (e s))).1‖ (‖(p : Qp p)‖ ^ j) := by
    induction j with
    | zero => exact ⟨0, fun s => le_max_of_le_right (by rw [pow_zero]; exact Subtype.prop (p := (· ∈ O p)) _)⟩
    | succ j ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨.C c * X - (p : (O p)[X]) * Q.comp P, fun s => ?_⟩
      have := norm_mul_le_of_le (norm_neg (p : Qp p)).le ((norm_dvd (sub_dvd_eval_sub _ _ Q)).trans (hP s))
      rw [mul_max_of_nonneg _ _ (norm_nonneg _), ← pow_succ'] at this
      refine le_of_eq_of_le (congrArg norm ?_) ((norm_add_le_max _ _).trans (max_le (le_max_left _ _)
        (this.trans (max_le_max_right _ (mul_le_of_le_one_left (norm_nonneg _) norm_p_lt.le)))))
      simp; ring
  choose P hP using this
  choose Q hQ using fun n : ℕ => exists_pow (p := p) n.factorial
  refine mem_closure_of_tendsto (b := atTop) (f := fun n s => ((P (Q n) n).eval s).1) (tendsto_pi_nhds.2 fun s => ?_)
    (.of_forall fun n => ⟨P (Q n) n, rfl⟩)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => hP (Q n) n s) ?_)
  convert (((tendsto_padicLogarithm (h1 s)).div_const ((p : Qp p) ^ 2)).const_sub (c * s).1).norm.max
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : Qp p)) norm_p_lt) using 2 with n
  · have := congr((eval (e s) $(hQ n)).1)
    simp at this
    simp [this, div_div, hp.out.ne_zero, n.factorial_ne_zero]
  · simp [h, hp.out.ne_zero]

theorem exists_sheets (c : O p) {m : ℕ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (hr : r ^ p ^ m = ‖(p : Qp p)‖) : ∃ z w : O p → Fin (p ^ m) → Qp p,
    (∀ s k, ‖z s k‖ ≤ r) ∧ (∀ s k, p ^ m * padicLogarithm (z s k + 1) = p ^ 2 * (c * s).1) ∧ z 0 0 = 0 ∧ (∀ k, w 0 k = 0 ↔ k ≠ 0) ∧
    ∀ n : ℕ, ∃ b, ∃ g ∈ IntegralPolynomialLimits p, ‖b‖ ≤ r ^ n ∧ ∀ s, ∑ k, w s k * z s k ^ n = b * g s := by
  obtain ⟨H, hH⟩ : ∃ H : ℤ[X], (X - 1) ^ p ^ m = X ^ p ^ m - 1 + (p : ℤ[X]) * H :=
    (exists_add_pow_prime_pow_eq hp.out (X - 1 : ℤ[X]) 1 m).elim fun H h => ⟨(1 - X) * H, by rw [sub_add_cancel] at h; rw [h]; ring⟩
  have q0 := NeZero.ne (p ^ m)
  choose e e0 e1 e2 using fun s => exists_padicLogarithm_eq (c * s)
  have (x : Qp p) : ∃ z, z ^ p ^ m = x ∧ (x = 1 → z = 1) := by
    by_cases h : x = 1
    exacts [⟨1, by simp [h]⟩, by simpa [h] using IsAlgClosed.exists_pow_nat_eq x (NeZero.pos (p ^ m))]
  choose z z1 z0 using fun s => this (1 + p ^ 2 * (e s).1)
  replace z0 := z0 0 (by rw [norm_eq_zero.1 ((e0 0).trans (by simp))]; simp)
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (p ^ m)
  have pw (s) (k : ℕ) : (z s * ω ^ k) ^ p ^ m = 1 + p ^ 2 * (e s).1 := by rw [mul_pow, pow_right_comm, hω.1, z1]; simp
  have nm (s) (k : ℕ) : ‖z s * ω ^ k‖ = 1 := by rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) q0, ← norm_pow, pw, e1]
  have geo {j : ℕ} (h : ¬ p ^ m ∣ j) : ∑ k : Fin (p ^ m), (ω ^ j) ^ k.1 = 0 := by
    rw [← Finset.sum_range, geom_sum_eq (mt (hω.2 j) h), pow_right_comm, hω.1]; simp
  have tr (n : ℕ) (P : ℤ[X]) : ∃ g ∈ IntegralPolynomialLimits p, ∀ s, ∑ k : Fin (p ^ m), aeval (z s * ω ^ k.1) (P * (X - 1) ^ (p ^ m * n)) = p ^ n * g s := by
    induction n generalizing P with
    | zero =>
      refine ⟨fun s => ∑ k : Fin (p ^ m), aeval (z s * ω ^ k.1) P, ?_, by simp⟩
      induction P using Polynomial.induction_on' with
      | add P Q a b => simp only [map_add, Finset.sum_add_distrib]; exact add_mem a b
      | monomial j a =>
        simp only [aeval_monomial, ← Finset.mul_sum]
        refine (IntegralPolynomialLimits p).mul_mem (intCast_mem _ a) ?_
        obtain ⟨j, rfl⟩ | h := em (p ^ m ∣ j)
        · simp only [pow_mul, pw, Finset.sum_const]
          exact nsmul_mem (pow_mem (add_mem (one_mem _) (mul_mem (pow_mem (natCast_mem _ p) 2) (exp_mem e1 e2))) j) _
        · simp only [mul_pow, ← Finset.mul_sum, pow_right_comm ω _ j, geo h, mul_zero]; exact zero_mem _
    | succ n ih =>
      obtain ⟨f, f1, f2⟩ := ih P
      obtain ⟨g, g1, g2⟩ := ih (P * H)
      refine ⟨_, add_mem (mul_mem (mul_mem (natCast_mem _ p) (exp_mem e1 e2)) f1) g1, fun s => ?_⟩
      trans p ^ 2 * (e s).1 * (p ^ n * f s) + p * (p ^ n * g s)
      swap; · simp; ring
      rw [← f2, ← g2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.mul_succ, pow_add, hH]
      exact Finset.sum_congr rfl fun k _ => by simp [pw]; ring
  let L : ℤ[X] := ∑ k : Fin (p ^ m), X ^ k.1
  refine ⟨fun s k => z s * ω ^ k.1 - 1, fun s k => p * aeval (z s * ω ^ k.1) L, fun s k => ?_, fun s k => ?_, by simp [z0], fun k => ?_, fun n => ?_⟩
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) r0 q0, hr, ← norm_pow]
    let x : O p := ⟨_, (nm s k).le⟩
    suffices (p : O p) ∣ (x - 1) ^ p ^ m by simpa [x] using norm_dvd this
    refine ⟨p * e s + aeval x H, ?_⟩
    simpa [show x ^ p ^ m = 1 + p ^ 2 * e s from Subtype.ext (pw s k), mul_add, sq, mul_assoc] using congr(aeval x $hH)
  · rw [sub_add_cancel, ← e2, ← pw s k, plog_pow (nm _ _), Nat.cast_pow]
  · obtain rfl | h := eq_or_ne k 0
    · simp [L, z0, hp.out.ne_zero]
    · simp [L, z0, h, geo (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (by simpa)) k.2)]
  · obtain ⟨g, g1, g2⟩ := tr (n / p ^ m) (L * (X - 1) ^ (n % p ^ m))
    refine ⟨p * p ^ (n / p ^ m), g, g1, ?_, fun s => ?_⟩
    · rw [← pow_succ', norm_pow, ← hr, ← pow_mul]
      exact pow_le_pow_of_le_one r0 r1 (Nat.lt_mul_div_succ _ (NeZero.pos _)).le
    · rw [mul_assoc, ← g2, mul_assoc, ← pow_add, Nat.mod_add_div]; simp [Finset.mul_sum, mul_assoc]

variable {σ C : Type} [Fintype σ] [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]

theorem eq_zero {Y : Set (Chars p σ)} {y : Chars p σ → C} (h : HolOn Y y) (u : σ → Qp p) {t : ℕ → Qp p} (inj : t.Injective) {R : ℝ}
    (bd : ∀ k, ‖t k‖ ≤ R) (mem : ∀ t ξ, (∀ i, padicLogarithm (coord ξ i + 1) = t * u i) → ξ ∈ Y)
    (zero : ∀ k ξ, (∀ i, padicLogarithm (coord ξ i + 1) = t k * u i) → y ξ = 0) : y 1 = 0 := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  have p0 : (p : Qp p) ≠ 0 := norm_pos_iff.1 norm_p_pos
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : Qp p)) norm_p_lt).mul_const (max R ‖u‖)).eventually_le_const
    (u := 1 / 2) (by simp)).exists
  have sm {x : Qp p} (h : ‖x‖ ≤ max R ‖u‖) : ∃ c : O p, c.1 = p ^ m * x ∧ ‖c.1‖ ≤ 1 / 2 :=
    have := (norm_mul_le_of_le (norm_pow (p : Qp p) m).le h).trans hm
    ⟨⟨_, this.trans one_half_lt_one.le⟩, rfl, this⟩
  choose s s1 s2 using fun k => sm (le_max_of_le_left (bd k))
  choose c c1 _ using fun i => sm (le_max_of_le_right (norm_le_pi_norm u i))
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, r ^ p ^ (2 * m + 2) = ‖(p : Qp p)‖ :=
    ⟨_, Real.rpow_pos_of_pos norm_p_pos _, Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne _)⟩
  have r1 := (pow_lt_one_iff_of_nonneg r0.le (NeZero.ne _)).1 (hr.trans_lt norm_p_lt)
  choose z w zr lg z0 w0 b g an hb tr using fun i => exists_sheets (c i) r0.le r1.le hr
  choose ξ hξ uq using fun s (k : σ → Fin (p ^ (2 * m + 2))) => Disc.unique_char (fun i => z i s (k i)) fun _ => (zr _ _ _).trans_lt r1
  beta_reduce at hξ uq
  replace lg (s k i) : padicLogarithm (coord (ξ s k) i + 1) = s.1 / p ^ m * u i := by
    rw [hξ, ← mul_right_inj' (pow_ne_zero (2 * m + 2) p0), lg, Subring.coe_mul, c1]; field_simp; ring
  obtain ⟨a, cv, ha⟩ := h r r0 r1
  let F (s) := ∑ k : σ → _, (∏ i, w i s (k i)) • y (ξ s k)
  have sum (s) : HasSum (fun n : σ →₀ ℕ => (∏ i, g i (n i)) s • (∏ i, b i (n i)) • a.coeff n) (F s) := by
    have (k : σ → _) : HasSum (fun n => a.coeff n * Disc.mon C (ξ s k) n) (y (ξ s k)) := by
      have le (i) : ‖coord (ξ s k) i‖ ≤ r := hξ s k ▸ zr _ _ _
      rw [ha _ (mem _ _ (lg s k)) le, Disc.ev_eq]
      refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun n => ?_) cv)).hasSum
      rw [norm_mul, Disc.norm_mon, Disc.wt, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      gcongr; exact le _
    refine (hasSum_sum fun k _ => (this k).const_smul (∏ i, w i s (k i))).congr_fun fun n => ?_
    simp only [smul_smul, Finset.prod_apply, ← Finset.prod_mul_distrib, mul_comm (g _ _ _), ← tr, Fintype.prod_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by simp [Algebra.smul_def, Disc.mon, hξ, Finset.prod_mul_distrib]; ring
  obtain ⟨M, hM⟩ := cv.bddAbove_range_of_cofinite
  replace hM (n : σ →₀ ℕ) : ‖(∏ i, b i (n i)) • a.coeff n‖ ≤ M := le_trans (by
    beta_reduce
    rw [norm_smul, mul_comm, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]; gcongr; exact hb _ _) (hM ⟨n, rfl⟩)
  have Fz (k) : F (s k) = 0 := Finset.sum_eq_zero fun j _ => smul_eq_zero_of_right _ (zero k _ (by simp [lg, s1, p0]))
  have (N : ℕ) : ‖F 0‖ ≤ (1 / 2) ^ N * M := by
    obtain ⟨l, hl⟩ := exists_comb (t := fun k : Fin N => s k) fun i j e => Fin.ext (inj (by simpa [s1, p0] using congrArg Subtype.val e))
    have := (sum 0).sub (hasSum_sum (s := .univ) fun (k : Fin N) _ => (sum (s k)).const_smul (l k))
    simp only [Fz, smul_zero, Finset.sum_const_zero, sub_zero] at this
    refine Disc.norm_hasSum_le this (mul_nonneg (by positivity) ((norm_nonneg _).trans (hM 0))) fun n => ?_
    have := hM n
    generalize (∏ i, b i (n i)) • a.coeff n = x at this
    simp only [smul_smul, ← Finset.sum_smul, ← sub_smul, norm_smul]
    gcongr
    exact (hl _ (prod_mem fun i _ => an i (n i))).trans ((Finset.prod_le_prod₀ (by simp) fun k _ => s2 _).trans (by simp))
  have : F 0 = 0 := by simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).mul_const M) this
  simp only [F] at this
  rw [Fintype.sum_eq_single 0 fun k h => by simp [Finset.prod_eq_zero_iff, w0, show ∃ i, ¬ k i = 0 from Function.ne_iff.1 h],
    ← uq 0 0 1 (by ext; simp [z0, coord])] at this
  simpa [Finset.prod_eq_zero_iff, w0] using this

end ArtinSoluble.P.Line
