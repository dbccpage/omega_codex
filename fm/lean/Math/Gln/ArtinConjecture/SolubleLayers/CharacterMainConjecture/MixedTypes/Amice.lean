import Mathlib

noncomputable section
namespace ArtinSoluble.C.Mix.Amice
open Polynomial Filter Topology IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [NormedField k] {P Q : k[X]} {M M' : ℝ} {N : ℕ}

def rs (N : ℕ) (x : ℤ_[p]) : ℕ := (PadicInt.toZModPow N x).val

theorem sub_rs_mem_span_pow (N : ℕ) (x : ℤ_[p]) : x - rs N x ∈ Ideal.span {(p : ℤ_[p]) ^ N} := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, rs, ZMod.natCast_zmod_val, sub_self]

theorem isLocallyConstant_rs (N : ℕ) : IsLocallyConstant (rs (p := p) N) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-N : ℤ))] with y hy
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff] at hy
  rw [rs, hy, rs]

theorem tendsto_zero_of_rs_approx {φ : ℤ_[p] → k} (h : Continuous φ) {a : ℕ → k} (b : ∀ N ε, (∀ x, ‖φ x - φ (rs N x)‖ ≤ ε) → ‖a N‖ ≤ M * ε) :
    Tendsto a atTop (𝓝 0) := Metric.tendsto_nhds.2 fun r hr => by
  obtain ⟨ε, e0, lt⟩ := exists_pos_mul_lt hr M
  obtain ⟨δ, d0, hδ⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous h) ε e0
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p d0
  simp only [dist_eq_norm, sub_zero] at hδ ⊢
  exact eventually_atTop.2 ⟨n, fun N le => (b N ε fun x => (hδ (((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le) (sub_rs_mem_span_pow N x))).trans_lt hn)).le).trans_lt lt⟩

theorem char_eq {ν : Multiplicative ℤ_[p] →* kˣ} (h : ∀ x, ν x ^ p ^ N = 1) (x : Multiplicative ℤ_[p]) :
    (ν x : k) = ν (.ofAdd 1) ^ rs N x.toAdd := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (sub_rs_mem_span_pow N x.toAdd)
  have : x = .ofAdd 1 ^ rs N x.toAdd * .ofAdd y ^ p ^ N := Multiplicative.toAdd.injective (by simp [← hy])
  simpa [h] using congrArg (fun x => (ν x : k)) this

theorem exists_char {ζ : k} (h : ζ ^ p ^ N = 1) : ∃ ν : Multiplicative ℤ_[p] →* kˣ, (∀ x, ν x ^ p ^ N = 1) ∧ ν (.ofAdd 1) = ζ := by
  refine ⟨((AddChar.zmodChar _ h).compAddMonoidHom (PadicInt.toZModPow N).toAddMonoidHom).toMonoidHom.toHomUnits, fun x => Units.ext ?_, ?_⟩
  · exact (pow_right_comm ζ (rs N x.toAdd) (p ^ N)).trans (by simp [h])
  · simpa using AddChar.zmodChar_apply' h 1

def int (φ : ℕ → k) : k[X] →ₗ[k] k := lsum fun i => LinearMap.mulRight k (φ i)

@[simp] theorem int_monomial (φ : ℕ → k) (i a) : int φ (monomial i a) = a * φ i := by simp [int]

theorem eval_eq_int (x : k) : P.eval x = int (x ^ ·) P := eval_eq_sum

theorem int_sub (φ ψ : ℕ → k) : int (φ - ψ) P = int φ P - int ψ P := by simp [int, Polynomial.sum, mul_sub]

theorem taylor_eq_int (n) : (taylor 1 P).coeff n = int (fun i => (i.choose n : k)) P := by
  induction P using Polynomial.induction_on' with
  | add a b h h' => simp [h, h']
  | monomial i a => simp [coeff_X_add_one_pow]

def Bd (M : ℝ) (P : k[X]) : Prop := ∀ i, ‖P.coeff i‖ ≤ M

theorem Bd.nonneg (h : Bd M P) : 0 ≤ M := (norm_nonneg _).trans (h 0)

theorem bd_monomial {a : k} (h : ‖a‖ ≤ M) (n) : Bd M (monomial n a) := fun i => by
  rw [coeff_monomial]; split_ifs; exacts [h, le_trans (by simp) h]

def IsMellinTransform (F : PowerSeries k) (f : (Multiplicative ℤ_[p] →* kˣ) → k) : Prop := ∃ (M : ℝ) (P : ℕ → k[X]), (∀ N, Bd M (P N)) ∧
  (∀ N (ν : Multiplicative ℤ_[p] →* kˣ), (∀ x, ν x ^ p ^ N = 1) → f ν = (P N).eval ↑(ν (.ofAdd 1))) ∧
  ∀ n, Tendsto (fun N => (taylor 1 (P N)).coeff n) atTop (𝓝 (F.coeff n))

theorem mellin_of_bounded_measure (j : ℤ_[p] →+* k) (hj : Continuous j) (μ : (ℤ_[p] → k) →ₗ[k] k)
    (b : ∀ φ, Continuous φ → ∀ r, (∀ x, ‖φ x‖ ≤ r) → ‖μ φ‖ ≤ M * r) :
    IsMellinTransform (.mk fun n => μ fun x => j (Ring.choose x n)) fun ν => μ fun x => ν (.ofAdd x) := by
  let P (N : ℕ) : k[X] := ∑ a ∈ Finset.range (p ^ N), monomial a (μ fun x => if rs N x = a then 1 else 0)
  have hP (N φ) : int φ (P N) = μ fun x => φ (rs N x) := by
    simp only [P, map_sum, int_monomial, mul_comm _ (φ _)]
    simp only [← smul_eq_mul, ← map_smul, ← map_sum]
    exact congrArg μ (funext fun x => by simp [show rs N x < p ^ N from ZMod.val_lt _])
  refine ⟨M * 1, P, fun N i => ?_, fun N ν h => ?_, fun n => ?_⟩
  · rw [show (P N).coeff i = int (Pi.single i 1) (P N) by simp [P, coeff_monomial, Pi.single_apply], hP]
    exact b _ ((isLocallyConstant_rs N).comp (Pi.single i (1 : k))).continuous _ fun x => by rw [Function.comp, Pi.single_apply]; split_ifs <;> simp
  · rw [eval_eq_int, hP]; exact congrArg μ (funext fun x => char_eq h _)
  · have c := hj.comp (PadicInt.continuous_choose n)
    refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_rs_approx (M := M) c fun N ε h => ?_)
    rw [taylor_eq_int, hP, PowerSeries.coeff_mk, norm_sub_rev, ← map_sub]
    exact b _ (c.sub ((isLocallyConstant_rs N).comp fun i => (i.choose n : k)).continuous) _ (by simpa [Ring.choose_natCast] using h)

section
variable [IsUltrametricDist k] {F G : PowerSeries k} {f g : (Multiplicative ℤ_[p] →* kˣ) → k}

theorem Bd.mul (a : Bd M P) (b : Bd M' Q) : Bd (M * M') (P * Q) := fun i => by
  rw [coeff_mul]; exact norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a.nonneg b.nonneg) fun x _ => norm_mul_le_of_le (a _) (b _)

theorem Bd.sub (a : Bd M P) (b : Bd M' Q) : Bd (M + M') (P - Q) := fun i => by
  rw [coeff_sub]; exact norm_sub_le_of_le (a i) (b i)

theorem Bd.add (a : Bd M P) (b : Bd M Q) : Bd M (P + Q) := fun i => by
  rw [coeff_add]; exact (norm_add_le_max _ _).trans (max_le (a i) (b i))

theorem Bd.int_le (a : Bd M P) {φ : ℕ → k} (h : ∀ i, ‖φ i‖ ≤ M') : ‖int φ P‖ ≤ M * M' :=
  norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a.nonneg ((norm_nonneg _).trans (h 0))) fun _ _ => norm_mul_le_of_le (a _) (h _)

theorem IsMellinTransform.const (a : k) : IsMellinTransform (p := p) (.C a) fun _ => a :=
  ⟨‖a‖, fun _ => Polynomial.C a, fun _ => bd_monomial le_rfl 0, by simp, by simp [coeff_C, PowerSeries.coeff_C]⟩

theorem IsMellinTransform.mul : IsMellinTransform F f → IsMellinTransform G g → IsMellinTransform (F * G) (f * g) := fun ⟨_, P, a, b, c⟩ ⟨_, Q, a', b', c'⟩ =>
  ⟨_, fun N => P N * Q N, fun N => (a N).mul (a' N), fun N ν h => by simp [b N ν h, b' N ν h], fun n => by
    simp only [taylor_mul, coeff_mul, PowerSeries.coeff_mul]; exact tendsto_finset_sum _ fun _ _ => (c _).mul (c' _)⟩

theorem IsMellinTransform.prod {F : ℕ → PowerSeries k} {f : ℕ → _} (h : ∀ i, IsMellinTransform (p := p) (F i) (f i)) (n) :
    IsMellinTransform (∏ i ∈ Finset.range n, F i) (∏ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => have := IsMellinTransform.const (p := p) (1 : k); rwa [map_one] at this
  | succ n ih => simpa only [Finset.prod_range_succ] using ih.mul (h n)

variable [IsAlgClosed k] [CharZero k]

theorem IsMellinTransform.ext {j : ℤ_[p] →+* k} (hj : Continuous j) (a : IsMellinTransform F f) (b : IsMellinTransform G g)
    (h : ∀ N (ν : Multiplicative ℤ_[p] →* kˣ), (∀ x, ν x ^ p ^ N = 1) → f ν = g ν) : F = G := by
  obtain ⟨M, P, a, e, c⟩ := a
  obtain ⟨M', Q, a', e', c'⟩ := b
  refine PowerSeries.ext fun n => sub_eq_zero.1 (tendsto_nhds_unique ((c n).sub (c' n)) ?_)
  refine tendsto_zero_of_rs_approx (M := M + M') (hj.comp (PadicInt.continuous_choose n)) fun N ε le => ?_
  obtain ⟨R, hR⟩ : X ^ p ^ N - 1 ∣ P N - Q N := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ N)
    rw [X_pow_sub_one_eq_prod (NeZero.pos _) hζ]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _) fun z hz => dvd_iff_isRoot.2 ?_
    obtain ⟨ν, hν, rfl⟩ := exists_char ((mem_nthRootsFinset (NeZero.pos _) _).1 hz)
    simp [← e N ν hν, ← e' N ν hν, h N ν hν]
  have z : int (fun i => ((rs (p := p) N i).choose n : k)) (P N - Q N) = 0 := by
    rw [hR]; clear hR
    induction R using Polynomial.induction_on' with
    | add a b h h' => rw [mul_add, map_add, h, h', add_zero]
    | monomial i a =>
      rw [sub_mul, one_mul, X_pow_mul_monomial, map_sub]
      simp only [int_monomial, rs, map_natCast, ZMod.val_natCast, Nat.add_mod_right, sub_self]
  rw [← coeff_sub, ← map_sub, taylor_eq_int, ← sub_zero (int _ _), ← z, ← int_sub]
  exact ((a N).sub (a' N)).int_le fun i => by simpa [Ring.choose_natCast] using le i

theorem Bd.norm_eval (a : Bd M P) (q d : ℕ) [NeZero q] (h : ∀ z, z ^ q = 1 → z ^ d ≠ 1 → P.eval z = 0) : ‖P.eval 1 * d‖ ≤ M * ‖(q : k)‖ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k q
  have one (i : ℕ) : (ζ ^ i) ^ q = 1 := by rw [pow_right_comm, hζ.1, one_pow]
  have key (P : k[X]) : int (fun i => ∑ m ∈ .range d, ∑ j ∈ .range q, (ζ ^ (i + m)) ^ j) P =
      ∑ j ∈ .range q, P.eval (ζ ^ j) * ∑ m ∈ .range d, (ζ ^ j) ^ m := by
    induction P using Polynomial.induction_on' with
    | add a b h h' => simp [h, h', add_mul, Finset.sum_add_distrib]
    | monomial i a =>
      rw [int_monomial, Finset.sum_comm]
      simp only [Finset.mul_sum, eval_monomial]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  replace key := (key P).trans (Finset.sum_eq_single_of_mem 0 (by simp [NeZero.pos]) fun j hj j0 => by
    by_cases e : (ζ ^ j) ^ d = 1
    · simp [geom_sum_eq (hζ.pow_ne_one_of_pos_of_lt j0 (by simpa using hj)), e]
    · rw [h _ (one j) e, zero_mul])
  simp only [pow_zero, one_geom_sum] at key
  refine key ▸ a.int_le fun i => norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun m _ => ?_
  by_cases e : ζ ^ (i + m) = 1
  · simp [e]
  · simp [geom_sum_eq e, one]

end

variable [CharZero k]

variable (k) in
def cb (n : ℕ) : k[X] := Polynomial.C (n.factorial : k)⁻¹ * descPochhammer k n

theorem map_choose_eq_eval (j : ℤ_[p] →+* k) (x n) : j (Ring.choose x n) = (cb k n).eval (j x) := by
  rw [cb, eval_C_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), ← nsmul_eq_mul, ← map_nsmul,
    ← Ring.descPochhammer_eq_factorial_smul_choose, ← aeval_eq_smeval]
  induction n with
  | zero => simp
  | succ n ih => simp [descPochhammer_succ_right, ih]

theorem homogeneous (μ : k[X] →ₗ[k] k) {n m} (h : ∀ i < n, μ (cb k i) = 0) (le : m ≤ n) (a : k) :
    μ ((cb k m).comp (Polynomial.C a * X)) = a ^ n * μ (cb k m) := by
  let S : Sequence k := ⟨cb k, fun i => by
    rw [cb, degree_C_mul (by simp [i.factorial_ne_zero]), degree_eq_natDegree (monic_descPochhammer k i).ne_zero, descPochhammer_natDegree]⟩
  have z : degreeLT k n ≤ LinearMap.ker μ := by
    rw [← S.span_degreeLT fun i _ => by simp, Submodule.span_le]
    exact Set.image_subset_iff.2 h
  rw [← sub_eq_zero, ← smul_eq_mul (a ^ n), ← map_smul, ← map_sub]
  refine z (mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_))
  rw [coeff_sub, comp_C_mul_X_coeff, coeff_smul]
  obtain rfl | lt := hi.eq_or_lt
  · simp [mul_comm]
  · simp [show (cb k m).coeff i = 0 from coeff_eq_zero_of_natDegree_lt ((S.natDegree_eq m).trans_lt (le.trans_lt lt))]

end ArtinSoluble.C.Mix.Amice
