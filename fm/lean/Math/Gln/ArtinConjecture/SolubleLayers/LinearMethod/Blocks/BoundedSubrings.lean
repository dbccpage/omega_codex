import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.PrincipalUnitPowers
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Basic
open Filter Topology Bornology
noncomputable section
namespace ArtinSoluble.L.Blk
open ArtinSoluble.L.Pow
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {R S : Type} [NormedCommRing R] [NormedCommRing S] {c c' : ℕ}

structure Strict (c : ℕ) (δ : Kˣ →ₜ* Rˣ) : Prop where
  scale : IsScale (tOf δ)
  prime : ‖(p : R)‖ ≤ ‖tOf δ‖ ^ c
  ker : ∀ d : Kˣ, ‖(d : K) - 1‖ < 1 → Algebra.norm ℚ_[p] (d : K) = 1 → ‖(δ d : R) - 1‖ ≤ ‖tOf δ‖ ^ c

namespace StrictBoundaryNorm
variable {x y T τ : R}
variable (R) in
def big : Filter (Subring R) := ⨅ (O : Subring R) (_ : IsBounded (O : Set R)), 𝓟 (.Ici O)

variable (K) in
def gen : Kˣ := .mk0 (p + 1) (Nat.cast_add_one_ne_zero p)
@[simp] theorem coe_gen : (gen K : K) = p + 1 := rfl
theorem tOf_eq (δ : Kˣ →ₜ* Rˣ) : tOf δ = δ (gen K) - 1 := rfl
theorem gen_lt : ‖(gen K : K) - 1‖ < 1 := by rw [coe_gen, add_sub_cancel_right, norm_p p K]; exact inv_p_lt p
variable (K) in
def principalUnits₄ : Subgroup Kˣ where
  carrier := {u | ‖(u : K) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' {a b} h k := (mul_sub_one_le (x := (a : K)) (y := b) (max_lt h k).le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt h k)
  inv_mem' {u} h := by rwa [Set.mem_setOf, Units.val_inv_eq_inv_val, inv_sub_one (x := (u : K)) h]
theorem mem_principalUnits_iff_tendsto {u : Kˣ} : u ∈ principalUnits₄ K ↔ Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1) := by
  rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
  exact ⟨fun h => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε =>
    (eventually_pow p K h hε).mono fun _ k => mem_closedBall_iff_norm.2 (k _ le_rfl),
    fun h => (h.eventually (eventually_norm_sub_lt _ one_pos)).exists.elim fun _ h => lt_of_pow p (x := (u : K)) h⟩
theorem isCompact_prin_of_finiteDimensional [FiniteDimensional ℚ_[p] K] : IsCompact (principalUnits₄ K : Set Kˣ) := by
  have := FiniteDimensional.proper ℚ_[p] K
  convert Units.isEmbedding_val₀.isCompact_preimage' (Metric.isCompact_of_isClosed_isBounded
    (IsUltrametricDist.isClosed_ball (1 : K) 1) Metric.isBounded_ball) fun x h => ⟨.mk0 x (by rintro rfl; simp at h), rfl⟩
  exact Set.ext fun _ => mem_ball_iff_norm.symm

theorem scale_pow_mul (h : IsScale T) (n : ℕ) (x : R) : ‖T ^ n * x‖ = ‖T‖ ^ n * ‖x‖ := by
  induction n <;> simp [pow_succ', mul_assoc, h.mul, *]

theorem big_of {O : Subring R} (h : IsBounded (O : Set R)) : ∀ᶠ O' in big R, O ≤ O' :=
  mem_iInf_of_mem O (mem_iInf_of_mem h (mem_principal_self _))

section
variable [IsUltrametricDist R]
theorem bounded_closure {M : Submonoid R} (h : IsBounded (M : Set R)) : IsBounded (Subring.closure (M : Set R) : Set R) := by
  obtain ⟨B, h0, h⟩ := h.exists_pos_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨B, fun x hx => ?_⟩
  rw [SetLike.mem_coe, Subring.mem_closure_iff, Submonoid.closure_eq] at hx
  exact AddSubgroup.closure_induction h (by simpa using h0.le) (fun _ _ _ _ a b => add_le a b rfl) (by simp) hx
theorem big_iff {P : Subring R → Prop} : (∀ᶠ O in big R, P O) ↔ ∃ O : Subring R, IsBounded (O : Set R) ∧ ∀ ⦃O'⦄, O ≤ O' → P O' := by
  refine (hasBasis_biInf_principal' (fun (a : Subring R) ha b hb => ?_) ⟨_, bounded_closure (M := ⊥) isBounded_singleton⟩).eventually_iff
  exact ⟨_, bounded_closure (M := a.toSubmonoid ⊔ b.toSubmonoid) (by rw [Submonoid.coe_sup]; exact isBounded_mul ha hb),
    Set.Ici_subset_Ici.2 fun _ h => Subring.subset_closure (Submonoid.mem_sup_left h),
    Set.Ici_subset_Ici.2 fun _ h => Subring.subset_closure (Submonoid.mem_sup_right h)⟩
theorem big_exists {P : Subring R → Prop} (h : ∀ᶠ O in big R, P O) : ∃ O : Subring R, IsBounded (O : Set R) ∧ P O :=
  (big_iff.1 h).imp fun _ h => ⟨h.1, h.2 le_rfl⟩
theorem big_monoid (M : Submonoid R) (h : IsBounded (M : Set R)) : ∀ᶠ O in big R, ∀ x ∈ M, x ∈ O :=
  (big_of (bounded_closure h)).mono fun _ h _ k => h (Subring.subset_closure k)
variable (R) in
theorem big_ball : ∀ᶠ O in big R, ∀ x, ‖x‖ ≤ 1 → x ∈ O :=
  (big_monoid ⟨⟨{x : R | ∀ y, ‖x * y‖ ≤ ‖y‖}, fun a b y => by rw [mul_assoc]; exact (a _).trans (b y)⟩, fun _ => by simp⟩
    (isBounded_iff_forall_norm_le.2 ⟨‖(1 : R)‖, fun x h => by simpa using h 1⟩)).mono fun _ h x k =>
      h x fun y => (norm_mul_le_of_le k le_rfl).trans_eq (one_mul _)
theorem big_root {n : ℕ} (hn : 0 < n) (h : ∀ᶠ O in big R, x ^ n ∈ O) : ∀ᶠ O in big R, x ∈ O := by
  obtain ⟨O, b, h⟩ := big_exists h
  refine (big_monoid (.powers x) ((isBounded_mul b ((Set.finite_Iio n).image (x ^ ·)).isBounded).subset ?_)).mono
    fun _ h => h x (Submonoid.mem_powers x)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, pow_mem h (k / n), _, ⟨_, k.mod_lt hn, rfl⟩, by simp only [← pow_mul, ← pow_add, Nat.div_add_mod]⟩
theorem big_inv [CompleteSpace R] (h : Tendsto (fun n : ℕ => T ^ n) atTop (𝓝 0)) (k : ∀ᶠ O in big R, x ∈ O) :
    ∃ v, v * (1 - T * x) = 1 ∧ ∀ᶠ O in big R, v ∈ O := by
  obtain ⟨O, b, hx, hT⟩ := big_exists (k.and (big_monoid (.powers T) (Metric.isBounded_range_of_tendsto _ h)))
  have s : Summable fun n : ℕ => (T * x) ^ n := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    simp only [Nat.cofinite_eq_atTop, mul_pow]
    exact h.zero_mul_isBoundedUnder_le (isBoundedUnder_of (b.exists_norm_le.imp fun _ h n => h _ (pow_mem hx n)))
  exact ⟨_, s.tsum_pow_mul_one_sub, (big_of (O := O.topologicalClosure) b.closure).mono fun _ h =>
    h (tsum_mem O.isClosed_topologicalClosure fun n => O.le_topologicalClosure (pow_mem (mul_mem (hT _ (Submonoid.mem_powers T)) hx) n))⟩
theorem big_char [FiniteDimensional ℚ_[p] K] (δ : Kˣ →ₜ* Rˣ) : ∀ᶠ O in big R, ∀ d ∈ principalUnits₄ K, (δ d : R) ∈ O :=
  (big_monoid ((principalUnits₄ K).toSubmonoid.map ((Units.coeHom R).comp δ.toMonoidHom))
    (isCompact_prin_of_finiteDimensional.image (Units.continuous_val.comp δ.continuous)).isBounded).mono fun _ h d k => h _ ⟨d, k, rfl⟩

theorem near_iff {δ : Kˣ →ₜ* Rˣ} : Near c δ ↔ ∃ τ, τ * tOf δ = 1 ∧ ∀ᶠ O in big R, τ ^ c * p ∈ O ∧
    ∀ d ∈ principalUnits₄ K, Algebra.norm ℚ_[p] (d : K) = 1 → τ ^ c * (δ d - 1) ∈ O := by
  have key {τ T : R} (e : τ * T = 1) (x : R) : τ ^ c * (T ^ c * x) = x := by rw [← mul_assoc, ← mul_pow, e, one_pow, one_mul]
  refine ⟨fun h => h.unit.exists_right_inv.imp fun τ e => ⟨(mul_comm _ _).trans e, (big_monoid _ h.bdd).mono fun O h =>
    ⟨h _ (Submonoid.subset_closure (.inl (key e _))), fun d a b => h _ (Submonoid.subset_closure (.inr ⟨d, a, b, key e _⟩))⟩⟩, ?_⟩
  rintro ⟨τ, e, h⟩
  obtain ⟨O, b, h, k⟩ := big_exists h
  refine ⟨.of_mul_eq_one_right τ e, b.subset ((Submonoid.closure_le (S := O.toSubmonoid)).2 ?_)⟩
  rintro x (q | ⟨d, a, b, q⟩) <;> rw [← key e x, q]
  exacts [h, k d a b]

theorem near_of_norm {δ : Kˣ →ₜ* Rˣ} (e : τ * tOf δ = 1) (h : ‖τ ^ c * p‖ ≤ 1)
    (k : ∀ d ∈ principalUnits₄ K, Algebra.norm ℚ_[p] (d : K) = 1 → ‖τ ^ c * (δ d - 1)‖ ≤ 1) : Near c δ :=
  near_iff.2 ⟨τ, e, (big_ball R).mono fun _ o => ⟨o _ h, fun d a b => o _ (k d a b)⟩⟩

theorem _root_.ArtinSoluble.L.Blk.Strict.near {δ : Kˣ →ₜ* Rˣ} (h : Strict c δ) : Near c δ := by
  obtain ⟨τ, e⟩ := h.scale.unit.exists_left_inv
  have key {x : R} (k : ‖x‖ ≤ ‖tOf δ‖ ^ c) : ‖τ ^ c * x‖ ≤ 1 := by
    nontriviality R
    rwa [← mul_le_iff_le_one_right (pow_pos (norm_pos_iff.2 h.scale.unit.ne_zero) c), ← scale_pow_mul h.scale, ← mul_assoc,
      ← mul_pow, mul_comm _ τ, e, one_pow, one_mul]
  exact near_of_norm e (key h.prime) fun d a b => key (h.ker d a b)

theorem scale_of_close [CompleteSpace R] (h : IsScale T) (k : ‖y - T‖ < ‖T‖) : IsScale y ∧ ‖y‖ = ‖T‖ := by
  have key {a b : R} (k : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by simpa [k.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm k.ne
  refine ⟨⟨?_, (key k).trans_lt h.lt, fun x => ?_⟩, key k⟩
  · obtain ⟨z, e⟩ : T ∣ T - y := h.unit.dvd
    rw [norm_sub_rev, e, h.mul] at k
    convert h.unit.mul (isUnit_one_sub_of_norm_lt_one (x := z) (by nlinarith [norm_nonneg T]))
    linear_combination -e
  obtain rfl | e := eq_or_ne x 0
  · simp
  rw [key k, ← h.mul]
  exact key (by rw [← sub_mul, h.mul]; exact (norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_right k (norm_pos_iff.2 e)))
end

variable [Algebra (Unr p) R] [Coef p R]
variable (p) in
include p in
theorem big_map {f : R →+* S} (hf : Continuous f) : Tendsto (Subring.comap f) (big S) (big R) := by
  refine tendsto_iInf.2 fun O => tendsto_iInf.2 fun b => tendsto_principal.2 <|
    (big_of (O := O.map f) ?_).mono fun _ => Subring.map_le_iff_le_comap.1
  obtain ⟨t, ht, -⟩ := Coef.tate (p := p) (R := R)
  obtain ⟨B, b⟩ := b.exists_norm_le
  obtain ⟨ε, hε, h⟩ := Metric.continuous_iff.1 hf 0 1 one_pos
  simp only [map_zero, dist_zero_right] at h
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).norm.mul_const B).eventually_lt_const (u := ε) (by simpa)).exists
  refine isBounded_iff_forall_norm_le.2 ⟨‖f ↑(t ^ n)⁻¹‖ * 1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← (t ^ n).inv_mul_cancel_left x, map_mul]
  exact norm_mul_le_of_le le_rfl (h _ ((norm_mul_le_of_le le_rfl (b x hx)).trans_lt hn)).le

variable [FiniteDimensional ℚ_[p] K] {δ : Kˣ →ₜ* Rˣ}
theorem nil (δ : Kˣ →ₜ* Rˣ) {d : Kˣ} (hd : d ∈ principalUnits₄ K) : Tendsto (fun n : ℕ => ((δ d : R) - 1) ^ n) atTop (𝓝 0) := by
  have := Coef.ultra p (R := R)
  obtain ⟨O, b, h⟩ := big_exists (big_char δ)
  obtain ⟨B, b⟩ := b.exists_norm_le
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  let I : Ideal O :=
    { carrier := {x | ∀ y : O, ‖(y : R) * x‖ ≤ ε}
      zero_mem' := fun _ => by simpa using hε.le
      add_mem' := fun a b y => add_le (a y) (b y) (mul_add ..)
      smul_mem' := fun z x a y => by simpa [mul_assoc] using a (y * z) }
  have key (x : ℕ → O) (t : Tendsto (fun n => (x n : R)) atTop (𝓝 0)) : ∃ n, x n ∈ I :=
    ((t.norm.const_mul B).eventually_le_const (u := ε) (by simpa)).exists.imp fun n h y => (norm_mul_le_of_le (b y y.2) le_rfl).trans h
  obtain ⟨k, hk⟩ := key (fun k => ⟨_, h d hd⟩ ^ p ^ k - 1)
    (by simpa using (((Units.continuous_val.comp (map_continuous δ)).tendsto 1).comp (mem_principalUnits_iff_tendsto.1 hd)).sub_const 1)
  obtain ⟨n, hn⟩ := I.radical_idem.le <| Iwasawa.sub_one_mem_radical_of_pow hp.out (J := I.radical)
    (key (fun n => p ^ n) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Coef.norm_p (p := p) (R := R)))) (Ideal.le_radical hk)
  exact (eventually_ge_atTop n).mono fun m hm => by simpa using I.pow_mem_of_pow_mem hn hm 1

theorem near_mono (h : Near c' δ) (le : c ≤ c') : Near c δ := by
  have := Coef.ultra p (R := R)
  obtain ⟨τ, e, h⟩ := near_iff.1 h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  refine near_iff.2 ⟨τ, e, ?_⟩
  filter_upwards [h, big_char δ] with O h o
  have key {x : R} (h : τ ^ (k + c) * x ∈ O) : τ ^ c * x ∈ O := by
    simpa [← mul_assoc, pow_add, ← mul_pow, ← tOf_eq, (mul_comm _ _).trans e] using mul_mem (pow_mem (sub_mem (o _ gen_lt) O.one_mem) k) h
  exact ⟨key h.1, fun d a b => key (h.2 d a b)⟩

theorem near_map [IsUltrametricDist S] {f : R →+* S} {η : Kˣ →ₜ* Sˣ} (h : Near c δ) (hf : Continuous f)
    (k : ∀ u ∈ principalUnits₄ K, f (δ u) = η u) : Near c η := by
  have := Coef.ultra p (R := R)
  obtain ⟨τ, e, h⟩ := near_iff.1 h
  exact near_iff.2 ⟨f τ, by simpa [tOf_eq, k _ gen_lt] using congrArg f e,
    ((big_map p hf).eventually h).mono fun O h => ⟨by simpa using h.1, fun d a b => by simpa [k d a] using h.2 d a b⟩⟩

theorem near_twist (u : IsUnit (p : R)) (η : Kˣ →ₜ* Rˣ) (c : ℕ) : ∃ c', ∀ (S : Type) [NormedCommRing S] [Algebra (Unr p) S] [Coef p S]
    (f : R →+* S) (χ δ : Kˣ →ₜ* Sˣ), Continuous f → (∀ d ∈ principalUnits₄ K, (δ d : S) = χ d * f (η d)) → Near c' χ → Near c δ := by
  have := Coef.ultra p (R := R)
  obtain ⟨q, hq⟩ := u.exists_right_inv
  obtain ⟨t, ht, cov⟩ := (isCompact_prin_of_finiteDimensional (K := K)).elim_nhds_subcover (fun a => {d | ‖q * ((η d : R) - η a)‖ < 1}) fun a _ =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  obtain ⟨N, N0, hN⟩ := ((eventually_gt_atTop 0).and (t.eventually_all.2 fun a ha =>
    ((nil η (ht a ha)).const_mul q).norm.eventually_le_const (u := 1) (by simp))).exists
  refine ⟨(c + 2) * N, fun S _ _ _ f χ δ hf hδ h => near_mono ?_ (c.le_add_right 2)⟩
  have := Coef.ultra p (R := S)
  have := Coef.complete p (R := S)
  obtain ⟨τ, e, h1⟩ := near_iff.1 (near_mono h (Nat.le_mul_of_pos_right _ N0))
  obtain ⟨τ', e', h2⟩ := near_iff.1 h
  obtain rfl : τ = τ' := h.unit.mul_right_cancel (e.trans e'.symm)
  have ball : ∀ᶠ O in big S, ∀ {y x}, y * (p : S) ∈ O → ‖q * x‖ ≤ 1 → y * f x ∈ O :=
    ((big_map p hf).eventually (big_ball R)).mono fun O o y x a b => by
      have := mul_mem a (Subring.mem_comap.1 (o _ b))
      rwa [mul_assoc, ← map_natCast f, ← map_mul, ← mul_assoc, hq, one_mul] at this
  have sm : ∀ᶠ O in big S, ∀ d ∈ principalUnits₄ K, τ ^ (c + 2) * ((δ d : S) - χ d) ∈ O := by
    filter_upwards [h1, ball, big_char χ, t.eventually_all.2 fun a ha => big_root (x := τ ^ (c + 2) * f (η a - 1)) N0
      ((h2.and ball).mono fun O h => by rw [mul_pow, ← pow_mul, ← map_pow]; exact h.2 h.1.1 (hN a ha))] with O h b o k d hd
    obtain ⟨a, ha, l⟩ := Set.mem_iUnion₂.1 (cov hd)
    convert mul_mem (o d hd) (add_mem (b h.1 (le_of_lt l)) (k a ha)) using 1
    simp only [hδ d hd, map_sub, map_one]; ring
  obtain ⟨v, hv, o⟩ := big_inv (T := tOf χ) (nil χ gen_lt) (x := -(tOf χ ^ c * (τ ^ (c + 2) * ((δ (gen K) : S) - χ (gen K)))))
    ((sm.and (big_char χ)).mono fun O h => neg_mem (mul_mem (pow_mem (sub_mem (h.2 _ gen_lt) O.one_mem) c) (h.1 _ gen_lt)))
  refine near_iff.2 ⟨v * τ, ?_, ?_⟩
  · have : (τ * tOf χ) ^ (c + 1) = 1 := by rw [e, one_pow]
    rw [show (δ (gen K) : S) - χ (gen K) = tOf δ - tOf χ by simp [tOf_eq]] at hv
    linear_combination hv - v * τ * (tOf δ - tOf χ) * this + v * e
  filter_upwards [h1, sm, o] with O h k o
  simp only [mul_pow, mul_assoc]
  exact ⟨mul_mem (pow_mem o _) h.1, fun d a b => mul_mem (pow_mem o _) (by simpa [← mul_add] using add_mem (k d a) (h.2 d a b))⟩
end StrictBoundaryNorm
end ArtinSoluble.L.Blk
