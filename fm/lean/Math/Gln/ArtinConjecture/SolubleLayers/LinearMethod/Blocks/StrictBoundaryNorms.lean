import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundedSubrings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
open Filter Topology Bornology
noncomputable section
namespace ArtinSoluble.L.Blk
open ArtinSoluble.L.Pow
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {K K' : PField p} {R : Type} [NormedCommRing R] {c c' : ℕ} {δ : Kˣ →ₜ* Rˣ}

theorem Strict.mono (h : Strict c' δ) (le : c ≤ c') : Strict c δ :=
  have := pow_le_pow_of_le_one (norm_nonneg _) h.scale.lt.le le
  ⟨h.scale, h.prime.trans this, fun d a b => (h.ker d a b).trans this⟩

namespace StrictBoundaryNorm
def ctr (δ : Kˣ →ₜ* Rˣ) : ℝ := centre p ‖(Module.finrank ℚ_[p] K * p : ℚ_[p])‖ ‖tOf δ‖
theorem centre_pow (l τ : ℝ) (q : ℕ) : centre p l (τ ^ q) = centre p (l * q) τ := by
  rw [centre, centre, Real.logb_pow]; congr 1; ring

theorem norm_padicLog (odd : p ≠ 2) {x : ℚ_[p]} (h : ‖x - 1‖ < 1) : ‖padicLogarithm x‖ = ‖x - 1‖ := by
  obtain ⟨b, hb⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨_, h.le⟩).1 h
  obtain ⟨a, ha⟩ := odd_sq_dvd_geom_sum₂_sub 1 b (hp.out.odd_of_ne_two odd)
  replace hb : x = 1 + p * PadicInt.Coe.ringHom b := eq_add_of_sub_eq' (congrArg Subtype.val hb)
  replace ha := congrArg PadicInt.Coe.ringHom ha
  simp only [map_sub, map_sum, map_mul, map_pow, map_add, map_one, map_natCast, one_pow, mul_one, ← hb] at ha
  have : ‖x ^ p - 1‖ = (p : ℝ)⁻¹ * ‖x - 1‖ := by
    rw [← geom_sum_mul, eq_add_of_sub_eq ha, sq, mul_assoc, ← mul_add_one, norm_mul, norm_mul, Padic.norm_p, norm_of_sub_one, mul_one]
    rw [add_sub_cancel_right, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) Padic.norm_p_lt_one a.2
  simpa [this, (HasLog.of_lt p h).padicLog_pow, hp.out.ne_zero] using HasLog.norm_padicLog_eq₂ (this.trans_lt (mul_lt_of_lt_one_right (inv_p_pos p) h))

variable (p) in
theorem pow_lt (n : ℕ) : ‖(p + 1 : ℚ_[p]) ^ n - 1‖ < 1 := (pow_sub_one_le (inv_p_lt p).le (by simp) n).trans_lt (inv_p_lt p)
theorem pow_ne {n : ℕ} (h : n ≠ 0) : (p + 1 : ℚ_[p]) ^ n ≠ 1 := by norm_cast; simp [h, hp.out.ne_zero]
theorem norm_pow_sub (odd : p ≠ 2) (n : ℕ) : ‖(p + 1 : ℚ_[p]) ^ n - 1‖ = ‖(n * p : ℚ_[p])‖ := by
  have h := pow_lt p 1
  rw [pow_one] at h
  rw [← norm_padicLog odd (pow_lt p n), (HasLog.of_lt p h).padicLog_pow, norm_mul, norm_padicLog odd h]; simp
theorem norm_natCast (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ) : Algebra.norm k (n + 1 : L) = (n + 1) ^ Module.finrank k L := by
  rw [← Algebra.norm_algebraMap, map_add (algebraMap k L), map_natCast, map_one]
theorem norm_gen : Algebra.norm ℚ_[p] (gen K : K) = (p + 1) ^ Module.finrank ℚ_[p] K := norm_natCast ℚ_[p] K p

theorem exists_gauge {O : Subring R} (b : IsBounded (O : Set R)) (ball : ∀ x, ‖x‖ ≤ 1 → x ∈ O) (T : Rˣ) (hT : (T : R) ∈ O)
    (nil : Tendsto (fun n : ℕ => (T : R) ^ n) atTop (𝓝 0)) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    ∃ (S : Type) (_ : NormedCommRing S) (e : R ≃+* S), IsUltrametricDist S ∧ Continuous e ∧ Continuous e.symm ∧
      (∀ x ∈ O, ‖e x‖ ≤ 1) ∧ ∀ x, ‖e T * x‖ = r * ‖x‖ := by
  obtain ⟨N, N0, le, lt⟩ : ∃ N : R → ℝ, (∀ x, 0 ≤ N x) ∧ (∀ (n : ℤ) {x o}, o ∈ O → x = ↑(T ^ n) * o → N x ≤ r ^ n) ∧
      ∀ {x a}, N x < a → ∃ n : ℤ, (∃ o ∈ O, x = ↑(T ^ n) * o) ∧ r ^ n < a := by
    let s (x : R) : Set ℝ := (r ^ ·) '' {n : ℤ | ∃ o ∈ O, x = ↑(T ^ n) * o}
    have h (x) : ∀ a ∈ s x, 0 ≤ a := Set.forall_mem_image.2 fun _ _ => by positivity
    refine ⟨fun x => sInf (s x), fun x => Real.sInf_nonneg (h x), fun n x o a e => csInf_le ⟨0, h x⟩ ⟨n, ⟨o, a, e⟩, rfl⟩, fun {x a} k => ?_⟩
    obtain ⟨n, hn⟩ := ((nil.mul_const x).norm.eventually_le_const (u := 1) (by simp)).exists
    exact Set.exists_mem_image.1 (exists_lt_of_csInf_lt (s := s x) ⟨_, -n, ⟨_, ball _ hn, by
      rw [zpow_neg, zpow_natCast]; exact ((T ^ n).inv_mul_cancel_left x).symm⟩, rfl⟩ k)
  have down {m n : ℤ} (h : m ≤ n) {o} (ho : o ∈ O) : ∃ o' ∈ O, ↑(T ^ n) * o = ↑(T ^ m) * o' := by
    obtain ⟨k, rfl⟩ := Int.le.dest h
    exact ⟨_, mul_mem (pow_mem hT k) ho, by simp [zpow_add, mul_assoc]⟩
  have mul (x y) : N (x * y) ≤ N x * N y := le_mul_of_forall_lt₀ fun a ha b hb => by
    obtain ⟨⟨m, ⟨x, hx, rfl⟩, hm⟩, n, ⟨y, hy, rfl⟩, hn⟩ := And.intro (lt ha) (lt hb)
    refine (le (m + n) (mul_mem hx hy) (by rw [zpow_add, Units.val_mul]; ring)).trans ?_
    rw [zpow_add₀ r0.ne']; exact (mul_lt_mul'' hm hn (by positivity) (by positivity)).le
  have add (x y) : N (x + y) ≤ max (N x) (N y) := le_of_forall_gt fun a h => by
    obtain ⟨⟨m, ⟨x, hx, rfl⟩, hm⟩, n, ⟨y, hy, rfl⟩, hn⟩ := (max_lt_iff.1 h).imp lt lt
    obtain ⟨⟨x, hx, e⟩, y, hy, e'⟩ := And.intro (down (min_le_left m n) hx) (down (min_le_right m n) hy)
    exact (le (min m n) (add_mem hx hy) (by rw [e, e', mul_add])).trans_lt (min_rec' (r ^ · < a) hm hn)
  have one (x) (h : x ∈ O) : N x ≤ 1 := by simpa using le 0 h rfl
  have neg (x) : N (-x) ≤ N x := by simpa using (mul (-1) x).trans (mul_le_of_le_one_left (N0 x) (one _ (neg_mem O.one_mem)))
  have sc (n : ℤ) (x) : N (↑(T ^ n) * x) ≤ r ^ n * N x := (mul _ _).trans (mul_le_mul_of_nonneg_right (le n O.one_mem (mul_one _).symm) (N0 x))
  have t1 (ε) (hε : 0 < ε) : ∀ᶠ x in 𝓝 0, N x < ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε r1
    exact ((tendsto_id.const_mul (↑(T ^ (n : ℤ))⁻¹ : R)).norm.eventually_le_const (u := 1) (by simp)).mono fun x h =>
      (le n (ball _ h) (Units.mul_inv_cancel_left _ _).symm).trans_lt hn
  have t2 (ε) (hε : 0 < ε) : ∃ a > 0, ∀ x, N x < a → ‖x‖ < ε := by
    obtain ⟨B, b⟩ := b.exists_norm_le
    obtain ⟨n, hn⟩ := ((nil.norm.mul_const B).eventually_lt_const (u := ε) (by simpa)).exists
    refine ⟨r ^ (n : ℤ), by positivity, fun x h => ?_⟩
    obtain ⟨m, ⟨x, hx, rfl⟩, hm⟩ := lt h
    obtain ⟨y, hy, e⟩ := down ((zpow_lt_zpow_iff_right_of_lt_one₀ r0 r1).1 hm).le hx
    simpa [e] using (norm_mul_le_of_le le_rfl (b y hy)).trans_lt hn
  have ex {A : Type} [CommRing A] (N : RingNorm A) : ∃ (S : Type) (_ : NormedCommRing S) (e : A ≃+* S), ∀ x, ‖e x‖ = N x :=
    ⟨A, { N.toNormedRing with mul_comm := mul_comm }, .refl A, fun _ => rfl⟩
  obtain ⟨S, _, e, he : ∀ x, ‖e x‖ = N x⟩ := ex (A := R)
    { toFun := N
      map_zero' := (le_of_forall_gt fun ε h => (t1 ε h).self_of_nhds).antisymm (N0 0)
      add_le' := fun x y => (add x y).trans (max_le_add_of_nonneg (N0 x) (N0 y))
      neg' := fun x => (neg x).antisymm (by simpa using neg (-x))
      mul_le' := mul
      eq_zero_of_map_eq_zero' := fun x h => norm_le_zero_iff.1 (le_of_forall_gt fun ε k => (t2 ε k).elim fun _ k => k.2 x (h.trans_lt k.1)) }
  refine ⟨S, ‹_›, e, .isUltrametricDist_of_forall_norm_add_le_max_norm (e.surjective.forall₂.2 (by simpa only [← map_add, he] using add)),
    continuous_of_tendsto_nhds_zero e (Metric.tendsto_nhds.2 (by simpa [he] using t1)),
    continuous_of_tendsto_nhds_zero e.symm (Metric.tendsto_nhds_nhds.2 (by simpa [e.surjective.forall, he] using t2)),
    by simpa only [he] using one, e.surjective.forall.2 fun x => ?_⟩
  rw [← map_mul, he, he]
  exact le_antisymm (by simpa using sc 1 x) ((le_inv_mul_iff₀ r0).1 (by simpa using sc (-1) (T * x)))

theorem bound_of_scale {S : Type} [NormedCommRing S] [Nontrivial R] (f : R ≃+* S) (hf : Continuous f) {T : R} (h : IsScale T)
    (k : ∀ y, ‖f T * y‖ = ‖T‖ * ‖y‖) : ∀ᶠ M in atTop, ∀ x, ‖f x‖ ≤ M * ‖x‖ := by
  have r0 := norm_pos_iff.2 h.unit.ne_zero
  obtain ⟨ε, hε, b⟩ := Metric.continuous_iff.1 hf 0 1 one_pos
  simp only [map_zero, dist_zero_right] at b
  have step (a : ℝ) : (∀ x, ‖x‖ < ‖T‖ * a * ε → ‖f x‖ < ‖T‖ * a) ↔ ∀ x, ‖x‖ < a * ε → ‖f x‖ < a := by
    rw [(IsUnit.isUnit_iff_mulLeft_bijective.1 h.unit).2.forall]
    simp only [map_mul, k, h.mul, mul_assoc, mul_lt_mul_iff_right₀ r0]
  have all (n : ℤ) : ∀ x, ‖x‖ < ‖T‖ ^ n * ε → ‖f x‖ < ‖T‖ ^ n := by
    induction n with
    | zero => simpa using b
    | succ n ih => rwa [zpow_add_one₀ r0.ne', mul_comm _ ‖T‖, step]
    | pred n ih => rwa [← step, ← zpow_one_add₀ r0.ne', add_sub_cancel]
  refine (eventually_ge_atTop (‖T‖⁻¹ / ε)).mono fun M hM x => ?_
  obtain rfl | e := eq_or_ne x 0
  · simp
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (div_pos (norm_pos_iff.2 e) hε) ((one_lt_inv₀ r0).2 h.lt)
  rw [div_lt_iff₀ hε, inv_zpow'] at h2
  grw [(all _ x h2).le, ← inv_zpow', zpow_add_one₀ (by positivity), h1, ← hM]
  exact le_of_eq (by ring)

variable (p) in
theorem scale_pow {N : ℕ} (hN : N ≠ 0) : ∃ q : ℕ, ‖(N : ℚ_[p])‖ * q = 1 ∧ ∀ {R : Type} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
    [Nontrivial R] {x : R}, IsScale (x - 1) → ‖(p : R)‖ ≤ ‖x - 1‖ ^ q → IsScale (x ^ N - 1) ∧ ‖x ^ N - 1‖ = ‖x - 1‖ ^ q := by
  induction N using Nat.recOnMul with
  | zero => exact (hN rfl).elim
  | one => exact ⟨1, by simp, fun h _ => by simpa⟩
  | mul a b ha hb =>
    obtain ⟨⟨q, e, ha⟩, r, e', hb⟩ := (mul_ne_zero_iff.1 hN).imp ha hb
    refine ⟨q * r, by push_cast; rw [norm_mul, mul_mul_mul_comm, e, e', one_mul], fun h k => ?_⟩
    obtain ⟨s, e⟩ := ha h (k.trans (pow_le_pow_of_le_one (norm_nonneg _) h.lt.le
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at e')))))
    simp only [pow_mul, ← e] at k ⊢
    exact hb s k
  | prime l hl =>
    obtain rfl | ne := eq_or_ne p l
    · refine ⟨p, by simp [hl.ne_zero], fun {R _ _ _ _ x} h k => ?_⟩
      have e : ‖(x - 1) ^ p‖ = ‖x - 1‖ ^ p := by rw [← pow_sub_one_mul hl.ne_zero, scale_pow_mul h, pow_sub_one_mul hl.ne_zero]
      let O : Subring R := ⟨⟨⟨⟨{x : R | ∀ y, ‖x * y‖ ≤ ‖y‖}, fun a b y => by rw [mul_assoc]; exact (a _).trans (b y)⟩, fun _ => by simp⟩,
        fun a b y => add_le (a y) (b y) (add_mul ..), fun _ => by simp⟩, fun a y => by simpa using a y⟩
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (⟨x - 1, fun y => (norm_mul_le_of_le h.lt.le le_rfl).trans_eq (one_mul _)⟩ : O) 1
      replace hr : (x - 1 + 1) ^ p = (x - 1) ^ p + 1 ^ p + p * (x - 1) * 1 * r := congrArg Subtype.val hr
      rw [← e]
      refine scale_of_close ⟨h.unit.pow p, e.trans_lt (pow_lt_one₀ (norm_nonneg _) h.lt hN), e ▸ scale_pow_mul h p⟩ ?_
      rw [e, show x ^ p - 1 - (x - 1) ^ p = r * (p * (x - 1)) by linear_combination hr]
      exact ((r.2 _).trans (norm_mul_le_of_le k le_rfl)).trans_lt (mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.2 h.unit.ne_zero) p) h.lt)
    have co := (Nat.coprime_primes hp.out hl).2 ne
    refine ⟨1, by simp [Padic.norm_natCast_eq_one_iff.2 co], fun {R _ _ _ _ x} h k => ?_⟩
    rw [pow_one] at k ⊢
    obtain ⟨a, b, e⟩ := co.isCoprime
    replace e : (a * p + b * l : R) = 1 := by simpa using congrArg (Int.cast (R := R)) e
    have int (a : ℤ) (y : R) : ‖a * y‖ ≤ ‖y‖ := by simpa using IsUltrametricDist.norm_zsmul_le y a
    have r0 := norm_pos_iff.2 h.unit.ne_zero
    obtain ⟨s, q⟩ := scale_of_close (y := b * (x ^ l - 1)) h <| (sub_le ((int b _).trans (pow_sub_linear h.lt.le l))
      ((int a (p * (x - 1))).trans ((norm_mul_le_of_le k le_rfl).trans_eq (sq _).symm))
      (by rw [nsmul_eq_mul]; linear_combination (x - 1) * e)).trans_lt (by nlinarith [h.lt])
    have n : ‖x ^ l - 1‖ = ‖x - 1‖ := (pow_sub_one_le h.lt.le le_rfl l).antisymm (q.ge.trans (int _ _))
    exact ⟨⟨isUnit_of_mul_isUnit_right s.unit, n.trans_lt h.lt,
      fun y => (norm_mul_le _ _).antisymm (by rw [n, ← q, ← s.mul, mul_assoc]; exact int _ _)⟩, n⟩

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K']

theorem exists_strict [Algebra (Unr p) R] [Coef p R] [Nontrivial R] (h : Near (c + 1) δ) :
    ∃ (S : Type) (_ : NormedCommRing S) (_ : Algebra (Unr p) S) (_ : Coef p S) (e : R ≃+* S) (η : Kˣ →ₜ* Sˣ),
      Spec e.toRingHom δ η ∧ Spec e.symm.toRingHom η δ ∧ Strict c η ∧
      (IsScale (tOf δ) → ‖tOf η‖ = ‖tOf δ‖ ∧ ∃ M, ∀ x, ‖e x‖ ≤ M * ‖x‖ ∧ ‖x‖ ≤ M * ‖e x‖) := by
  have := Coef.ultra p (R := R)
  have := Coef.complete p (R := R)
  obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (IsScale (tOf δ) → r = ‖tOf δ‖) := by
    by_cases s : IsScale (tOf δ)
    exacts [⟨_, norm_pos_iff.2 s.unit.ne_zero, s.lt, fun _ => rfl⟩, ⟨_, one_half_pos, one_half_lt_one, fun k => (s k).elim⟩]
  obtain ⟨τ, hτ, k⟩ := near_iff.1 h
  obtain ⟨O, b, k, ball, o⟩ := big_exists (k.and ((big_ball R).and (big_char δ)))
  obtain ⟨S, _, e, u, c1, c2, one, sc⟩ := exists_gauge b ball h.unit.unit (sub_mem (o _ gen_lt) O.one_mem) (nil δ gen_lt) r0 r1
  rw [IsUnit.unit_spec] at sc
  have := e.injective.nontrivial
  obtain rfl : ‖e (tOf δ)‖ = r := by
    simpa [(one_le_norm_one S).antisymm' (by simpa using one 1 O.one_mem)] using sc 1
  have s : IsScale (e (tOf δ)) := ⟨h.unit.map e, r1, sc⟩
  have key {x} (h : τ ^ (c + 1) * x ∈ O) : ‖e x‖ ≤ ‖e (tOf δ)‖ ^ (c + 1) := by
    have := mul_le_of_le_one_right (pow_pos r0 (c + 1)).le (one _ h)
    rwa [← scale_pow_mul s, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_comm _ τ, hτ, one_pow, one_mul] at this
  let _ := (e.toRingHom.comp (algebraMap (Unr p) R)).toAlgebra
  have t : tOf (push e.toRingHom c1 δ) = e (tOf δ) := by rw [tOf_eq δ, map_sub, map_one]; rfl
  have co : Coef p S := ⟨u, (UniformEquiv.mk e.toEquiv (uniformContinuous_addMonoidHom_of_continuous c1 :)
    (uniformContinuous_addMonoidHom_of_continuous c2 :)).completeSpace_iff.1 ‹_›, fun u => one _ (ball _ (Coef.norm_le u)),
    by simpa using (key k.1).trans_lt (pow_lt_one₀ r0.le r1 c.succ_ne_zero), s.unit.unit, r1, sc⟩
  refine ⟨S, inferInstance, inferInstance, co, e, push e.toRingHom c1 δ,
    ⟨⟨c1, fun _ => rfl⟩, fun _ => rfl⟩, ⟨⟨c2, fun _ => e.symm_apply_apply _⟩, fun _ => e.symm_apply_apply _⟩,
    .mono ⟨?_, ?_, fun d a b => ?_⟩ c.le_succ, fun q => ?_⟩ <;> rw [t]
  · exact s
  · simpa using key k.1
  · have := key (k.2 d a b); rwa [map_sub, map_one] at this
  exact ⟨hr q, ((bound_of_scale e c1 q (hr q ▸ sc)).and (bound_of_scale e.symm c2 s (by simpa [hr q] using q.mul))).exists.imp
    fun M h x => ⟨h.1 x, by simpa using h.2 (e x)⟩⟩

theorem cyc_eq {w : weil K} (h : deg w.1 = 0) : ((cyc w.1 : ℤ_[p]) : ℚ_[p]) = Algebra.norm ℚ_[p] (recip w : K) := by simp [algNorm_recip, h]

theorem exists_tip_recip_eq_gen_pow (h : K ≤ K') : ∃ U : InertiaSubgroupWithElement K, U.L = K' ∧ ∃ N : ℕ, N ≠ 0 ∧ recip U.γ = gen K ^ N := by
  obtain ⟨γ, hγ⟩ := recip_surjective (gen K)
  have d : deg γ.1 = 0 := by
    have := (norm_recip γ).symm
    rwa [hγ, norm_of_sub_one gen_lt, one_pow, zpow_eq_one_iff_right₀ (by positivity) (mod_cast hp.out.ne_one), neg_eq_zero] at this
  obtain ⟨N, hN, m : (γ ^ N).1 ∈ inertia K'⟩ := ((eventually_ne_atTop 0).and_frequently
    ((mapClusterPt_one_atTop_pow (⟨γ.1, mem_inertia.2 ⟨γ.2, d⟩⟩ : inertia K)).frequently
    (((isOpen_inertia (K := K')).preimage continuous_subtype_val).mem_nhds (inertia K').one_mem))).exists
  have e := cyc_eq (mem_inertia.1 m).2
  rw [map_pow recip, hγ, Units.val_pow_eq_pow_val, map_pow, norm_gen, ← pow_mul] at e
  exact ⟨⟨K', ‹_›, h, γ ^ N, m, fun k => pow_ne (p := p) (mul_ne_zero (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne' hN) (by rw [← e, k]; rfl),
    by rw [PadicInt.norm_def, PadicInt.coe_sub, e]; exact pow_lt p _⟩, rfl, N, hN, by rw [map_pow, hγ]⟩

theorem exists_tip_inertia_recip_mem_prin {P : weil K → Prop} (h : ∀ᶠ w in 𝓝 1, P w) :
    ∃ U : InertiaSubgroupWithElement K, (∀ w : weil K, w.1 ∈ inertia U.L → P w ∧ recip w ∈ principalUnits₄ K) ∧ ∃ N : ℕ, N ≠ 0 ∧ recip U.γ = gen K ^ N := by
  replace h := h.and (((Units.continuous_val.comp (map_continuous (recip (K := K)))).tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt _ one_pos))
  rw [nhds_subtype] at h
  obtain ⟨L, ⟨_, -⟩, hL⟩ := (hasBasis_inertia.comap _).eventually_iff.1 h
  refine (exists_tip_recip_eq_gen_pow (le_sup_left : K ≤ K ⊔ L)).imp fun U => .imp_left fun e w hw => hL ?_
  rw [e] at hw
  exact ⟨IntermediateField.fixingSubgroup_le le_sup_right hw.1, hw.2⟩

variable (K) in
theorem near_and_centre_eq_of_strict (odd : p ≠ 2) : ∃ U : InertiaSubgroupWithElement K, ∀ c', ∃ c, ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [Nontrivial R]
    {δ : Kˣ →ₜ* Rˣ}, Strict c δ → U.Near c' (δ (recip U.γ) - 1 : R) (ofChar δ) ∧ U.centre (δ (recip U.γ) - 1 : R) = ctr δ := by
  obtain ⟨U, hU, N, hN, e⟩ := exists_tip_inertia_recip_mem_prin (K := K) (eventually_true _)
  obtain ⟨q, hq, k⟩ := scale_pow p hN
  refine ⟨U, fun c => ⟨max q (q * c), fun {R _ _ _ _ δ} h => ?_⟩⟩
  have := Coef.ultra p (R := R)
  have := Coef.complete p (R := R)
  replace k := k (x := (δ (gen K) : R)) h.scale (h.mono (le_max_left ..)).prime
  replace h := h.mono (le_max_right ..)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← e, ← tOf_eq] at k
  refine ⟨⟨k.1, ?_, fun w a b _ _ => ?_, by simp⟩, ?_⟩
  · rw [k.2, ← pow_mul]; exact h.prime
  · simpa [k.2, pow_mul] using h.ker _ (hU w a).2 (by rw [← cyc_eq (mem_inertia.1 a).2, b]; rfl)
  rw [InertiaSubgroupWithElement.centre, k.2, centre_pow, PadicInt.norm_def, PadicInt.coe_sub, cyc_eq (mem_inertia.1 U.mem).2, e, Units.val_pow_eq_pow_val,
    map_pow, norm_gen, ← pow_mul, PadicInt.coe_one, norm_pow_sub odd, Nat.cast_mul, mul_right_comm, norm_mul, mul_assoc, hq, mul_one, ctr]

theorem exists_emb {s : Weil p} (h : ∀ w : weil K', s⁻¹ * w * s ∈ weil K) : ∃ j : K →ₐ[ℚ_[p]] K', ∀ x : K, gal s x = j x := by
  refine ⟨((gal s).toAlgHom.comp K.val).codRestrict K'.toSubalgebra fun x => (InfiniteGalois.fixedField_fixingSubgroup K').le fun g => ?_, fun _ => rfl⟩
  refine denseRange_weilToGalois.induction_on g ((Subgroup.isClosed_of_isOpen _
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (gal s x))).preimage continuous_subtype_val) fun w => ?_
  exact (gal s).symm_apply_eq.1 (h w x)

variable (K K') in
theorem strict_conj (s : Weil p) (c' : ℕ) : ∃ c, ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [Nontrivial R]
    {δ : Kˣ →ₜ* Rˣ} {δ' : K'ˣ →ₜ* Rˣ}, Conj s (ofChar δ) (ofChar δ') → Strict c δ → Strict c' δ' ∧ ctr δ' = ctr δ := by
  by_cases m : ∀ w : weil K', s⁻¹ * w * s ∈ weil K
  swap; exact ⟨0, fun k => (m k.conj_mem).elim⟩
  obtain ⟨j, hj⟩ := exists_emb m
  have tower {L M : Type} [Field L] [Field M] [Algebra ℚ_[p] L] [Algebra ℚ_[p] M] (j : L →ₐ[ℚ_[p]] M) : ∃ N,
      Module.finrank ℚ_[p] L * N = Module.finrank ℚ_[p] M ∧ @Algebra.norm L M _ _ j.toAlgebra (p + 1) = (p + 1) ^ N ∧
      ∀ x, Algebra.norm ℚ_[p] (@Algebra.norm L M _ _ j.toAlgebra x) = Algebra.norm ℚ_[p] x := by
    algebraize [j.toRingHom]
    exact ⟨_, Module.finrank_mul_finrank _ L M, norm_natCast L M p, fun _ => Algebra.norm_norm⟩
  obtain ⟨N, hN, g, nn⟩ := tower j
  obtain ⟨q, hq, k⟩ := scale_pow p (right_ne_zero_of_mul (hN.trans_ne Module.finrank_pos.ne'))
  refine ⟨max q (q * c'), fun {R _ _ _ _ δ δ'} co h => ?_⟩
  have := Coef.ultra p (R := R)
  have := Coef.complete p (R := R)
  have e (u) : (δ' u : R) = δ (normAlong j u) := by
    obtain ⟨w, rfl⟩ := recip_surjective u
    rw [← recip_conj hj]; exact (congrFun₂ (co.eq w) () ()).symm
  replace k := k (x := (δ (gen K) : R)) h.scale (h.mono (le_max_left ..)).prime
  replace h := h.mono (le_max_right ..)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← show normAlong j (gen K') = gen K ^ N from Units.ext g, ← e, ← tOf_eq, ← tOf_eq] at k
  refine ⟨⟨k.1, ?_, fun d a b => ?_⟩, ?_⟩
  · rw [k.2, ← pow_mul]; exact h.prime
  · rw [k.2, ← pow_mul, e]
    refine h.ker _ (lt_of_le_of_lt ?_ a) ((nn _).trans b)
    rw [← LocalCharacterWeights.norm_emb K.val, map_sub, map_one, normAlong, Units.coe_map, LocalCharacterWeights.emb_norm]
    exact Finset.prod_induction _ (fun x : PadicAlgCl p => ‖x - 1‖ ≤ ‖(d : K') - 1‖) (fun _ _ => mul_sub_one_le a.le) (by simp)
      fun τ _ => by rw [← LocalCharacterWeights.norm_emb τ, map_sub, map_one]
  rw [ctr, k.2, centre_pow, ← hN, Nat.cast_mul, mul_right_comm, norm_mul, mul_assoc, hq, mul_one, ctr]
end StrictBoundaryNorm
end ArtinSoluble.L.Blk
