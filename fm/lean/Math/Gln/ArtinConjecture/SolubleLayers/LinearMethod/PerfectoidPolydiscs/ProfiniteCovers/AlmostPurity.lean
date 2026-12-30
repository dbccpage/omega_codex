import Mathlib
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology IsUltrametricDist
namespace ArtinSoluble.L.BerkovichSpaces.Tr
variable {p : ℕ} [hp : Fact p.Prime] {G L : Type} [Group G] [NormedField L] [IsUltrametricDist L] [MulSemiringAction G L]
  [IsIsometricSMul G L] {a b x y : L} {r c C : ℝ}

theorem norm_le_of_eq_add (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) (e : x = a + b := by ring) : ‖x‖ ≤ r := e ▸ (norm_add_le_max _ _).trans (max_le h k)
theorem usub (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) (e : x = a - b := by ring) : ‖x‖ ≤ r := norm_le_of_eq_add h ((norm_neg b).trans_le k) (by rw [e]; ring)
theorem norm_act (σ : G) (x : L) : ‖σ • x‖ = ‖x‖ := by simpa using dist_smul σ x 0

theorem frob_fine (h : ‖y‖ ≤ ‖x‖) : ‖(x + y) ^ p - x ^ p - y ^ p‖ ≤ ‖(p : L)‖ * (‖x‖ ^ (p - 1) * ‖y‖) := by
  rw [(Commute.all x y).add_pow_prime_eq' hp.out, sub_sub, add_sub_cancel_left, norm_mul]
  gcongr
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  rw [Finset.mem_Ioo] at hk
  rw [norm_mul]; refine (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)).trans ?_
  obtain ⟨j, e, e'⟩ : ∃ j, p - k = j + 1 ∧ p - 1 = k + j := ⟨p - k - 1, by omega⟩
  rw [e, e', norm_mul, norm_pow, norm_pow, pow_succ, pow_add, mul_assoc]; gcongr

theorem frob_le (hx : ‖x ^ p‖ ≤ r) (hy : ‖y ^ p‖ ≤ r) : ‖(x + y) ^ p - x ^ p - y ^ p‖ ≤ ‖(p : L)‖ * r := by
  wlog h : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [add_comm, sub_right_comm]; exact this hy hx (le_of_not_ge h)
  refine (frob_fine h).trans ?_
  rw [norm_pow, ← pow_sub_one_mul hp.out.ne_zero] at hx
  gcongr; exact le_trans (by gcongr) hx

def roots (h : ‖(p : L)‖ ≤ c) (r0 : 0 ≤ r) : AddSubgroup (L × L) where
  carrier := {z | ‖z.1 ^ p‖ ≤ r ∧ ‖z.1 ^ p - z.2‖ ≤ c * r}
  zero_mem' := by simpa [hp.out.ne_zero, r0] using mul_nonneg ((norm_nonneg _).trans h) r0
  add_mem' {x y} a b := ⟨norm_le_of_eq_add (norm_le_of_eq_add a.1 b.1 rfl) ((frob_le a.1 b.1).trans (mul_le_of_le_one_left r0 (norm_natCast_le_one _ _))) (by dsimp; ring),
    norm_le_of_eq_add (norm_le_of_eq_add a.2 b.2 rfl) ((frob_le a.1 b.1).trans (by gcongr)) (by dsimp; ring)⟩
  neg_mem' {x} a := by
    have : ‖(-x.1) ^ p‖ ≤ r := by simpa using a.1
    exact ⟨this, (norm_neg _).ge.trans (norm_le_of_eq_add a.2 ((frob_le a.1 this).trans (by gcongr)) (by simp [hp.out.ne_zero]; ring))⟩

theorem root_le (c1 : c < 1) (h : ‖y - x‖ ≤ c * ‖x‖) : ‖y‖ ≤ ‖x‖ := norm_le_of_eq_add (h.trans (mul_le_of_le_one_left (norm_nonneg _) c1.le)) le_rfl

theorem near_one {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝 1, P c) (r1 : r < 1) : ∃ c < 1, r ≤ c ∧ 0 < c ∧ P c :=
  ((eventually_ge_nhds r1).and ((eventually_gt_nhds one_pos).and h)).exists_lt

variable (G L) in
def wild : Subgroup G where
  carrier := {σ | ∀ᶠ c in 𝓝 (1 : ℝ), ∀ b : L, ‖σ • b - b‖ ≤ c * ‖b‖}
  one_mem' := (eventually_gt_nhds one_pos).mono fun c h b => by rw [one_smul, sub_self, norm_zero]; positivity
  inv_mem' {σ} h := Eventually.mono h fun c h b => by simpa [norm_act, norm_sub_rev] using h (σ⁻¹ • b)
  mul_mem' {σ τ} h k := (Eventually.and h k).mono fun c h b => norm_le_of_eq_add (norm_act τ b ▸ h.1 (τ • b)) (h.2 b) (by rw [mul_smul]; ring)

instance : (wild G L).Normal := ⟨fun σ h τ => Eventually.mono h fun c h b => by
  rw [← norm_act τ⁻¹, ← norm_act τ⁻¹ b]; simpa [smul_sub, mul_smul] using h (τ⁻¹ • b)⟩

variable (p G L) in
def Perf : Prop := ∀ᶠ c in 𝓝 (1 : ℝ), ∀ x : L, (∀ σ : G, σ • x = x) → ∃ y : L, (∀ σ : G, σ • y = y) ∧ ‖y ^ p - x‖ ≤ c * ‖x‖

variable (G L) in
def boundedTensors (C : ℝ) : AddSubmonoid (G → L) := .closure {t | ∃ a b : L, ‖a‖ * ‖b‖ ≤ C ∧ t = fun σ => a * σ • b}

open Pointwise in
theorem prod_mem_ten {ι : Type} (s : Finset ι) {t : ι → G → L} (h : ∀ i, t i ∈ boundedTensors G L C) : ∏ i ∈ s, t i ∈ boundedTensors G L (C ^ s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact AddSubmonoid.subset_closure ⟨1, 1, by simp, by ext; simp⟩
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    refine AddSubmonoid.closure_mono ?_ ((AddSubmonoid.closure_mul_closure _ _).le (AddSubmonoid.mul_mem_mul (h i) ih))
    rintro _ ⟨_, ⟨a, b, h, rfl⟩, _, ⟨a', b', k, rfl⟩, rfl⟩
    refine ⟨a * a', b * b', ?_, by ext; simp [smul_mul']; ring⟩
    rw [norm_mul, norm_mul, mul_mul_mul_comm]; exact mul_le_mul h k (by positivity) (le_trans (by positivity) h)

variable (L) in
def Fix (N : Subgroup G) : Type := FixedPoints.subfield N L

namespace Fix
variable {N : Subgroup G}
instance : NormedField (Fix L N) := inferInstanceAs (NormedField (FixedPoints.subfield N L))
def val : Fix L N →+* L := Subfield.subtype _
theorem norm_val (x : Fix L N) : ‖val x‖ = ‖x‖ := rfl
instance : IsUltrametricDist (Fix L N) := ⟨fun x y z => IsUltrametricDist.dist_triangle_max (val x) (val y) (val z)⟩
variable [N.Normal]
instance : MulSemiringAction (G ⧸ N) (Fix L N) := .compHom _ (QuotientGroup.lift (M := Fix L N →+* Fix L N) N
  { toFun σ := (MulSemiringAction.toRingHom G L σ).restrict (FixedPoints.subfield N L) (FixedPoints.subfield N L) fun x h τ => by
      have : (σ⁻¹ * τ * σ) • x = x := h ⟨_, ‹N.Normal›.conj_mem' τ τ.2 σ⟩
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
    map_one' := RingHom.ext fun x => val.injective (one_smul G (val x))
    map_mul' σ τ := RingHom.ext fun x => val.injective (mul_smul σ τ (val x)) }
  fun σ h => RingHom.ext fun x => val.injective (x.2 ⟨σ, h⟩))
theorem val_smul (σ : G) (x : Fix L N) : val ((σ : G ⧸ N) • x) = σ • val x := rfl
instance : IsIsometricSMul (G ⧸ N) (Fix L N) := ⟨QuotientGroup.forall_mk.2 fun σ x y => isometry_smul L σ (val x) (val y)⟩
end Fix

theorem kummer (p1 : ‖(p : L)‖ < 1) (P : Perf p G L) {σ : G} (w : σ ∈ wild G L) {α ζ : L} (fix : ∀ τ : G, τ • α ^ p = α ^ p) (e : σ • α = ζ * α)
    (hζ : ‖(p : L)‖ ≤ ‖ζ - 1‖ ^ (p - 1)) : ‖ζ - 1‖ * ‖α‖ ≤ 0 := by
  obtain ⟨c, c1, pc, c0, P, w⟩ := near_one (Eventually.and P w) p1
  have low (b : L) (h : ∀ τ : G, τ • (α + b) = α + b) : ‖ζ - 1‖ * ‖α‖ ≤ c * ‖b‖ := by
    rw [← norm_mul, ← norm_neg]
    exact le_of_eq_of_le (congrArg _ (by linear_combination e - h σ + smul_add σ α b)) (w b)
  have (n : ℕ) : ∃ b : L, (∀ τ : G, τ • (α + b) = α + b) ∧ ‖b ^ p‖ ≤ c ^ n * ‖α‖ ^ p := by
    induction n with
    | zero => exact ⟨-α, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb, le⟩ := ih
      have h : ‖(α + b) ^ p - α ^ p - b ^ p‖ ≤ c * ‖b ^ p‖ := calc
        _ ≤ _ := frob_fine (le_of_pow_le_pow_left₀ hp.out.ne_zero (norm_nonneg _)
          ((norm_pow b p).ge.trans (le.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ c0.le c1.le)))))
        _ ≤ (‖ζ - 1‖ * ‖α‖) ^ (p - 1) * ‖b‖ := by rw [mul_pow, mul_assoc]; gcongr
        _ ≤ (c * ‖b‖) ^ (p - 1) * ‖b‖ := by gcongr ?_ ^ _ * _; exact low b hb
        _ ≤ _ := by
          rw [mul_pow, mul_assoc, pow_sub_one_mul hp.out.ne_zero, norm_pow]; gcongr
          exact pow_le_of_le_one c0.le c1.le (Nat.sub_ne_zero_of_lt hp.out.one_lt)
      obtain ⟨y, hy, k⟩ := P ((α + b) ^ p - α ^ p) fun τ => by rw [smul_sub, fix, smul_pow', hb]
      have l := root_le c1 h
      have := ((roots pc (norm_nonneg (b ^ p))).sub_mem (x := (b, _)) (y := (y, _)) ⟨le_rfl, (norm_sub_rev _ _).trans_le h⟩
        ⟨(root_le c1 k).trans l, k.trans (by gcongr)⟩).2
      rw [Prod.snd_sub, sub_self, sub_zero] at this
      exact ⟨b - y, fun τ => by rw [← add_sub_assoc, smul_sub, hb, hy], this.trans (by rw [pow_succ' c, mul_assoc]; gcongr)⟩
  refine not_lt.1 fun h => (pow_pos h p).not_ge ((ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one c0.le c1).mul_const (‖α‖ ^ p))
    fun n => ?_).trans_eq (zero_mul _))
  obtain ⟨b, hb, le⟩ := this n
  rw [norm_pow] at le
  exact (pow_le_pow_left₀ h.le ((low b hb).trans (mul_le_of_le_one_left (norm_nonneg _) c1.le)) p).trans le

theorem norm_cyc {n : ℕ} {ζ : L} (h : IsPrimitiveRoot ζ (n + 1)) : ‖((n + 1 : ℕ) : L)‖ ≤ ‖ζ - 1‖ ^ n := by
  rw [Nat.cast_succ, ← h.prod_one_sub_pow_eq_order, norm_prod, Finset.pow_eq_prod_const]
  gcongr with k
  rw [norm_sub_rev, ← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by
    simp [(h.isOfFinOrder n.succ_ne_zero).norm_eq_one])

variable [Fintype G]

theorem smul_trace (b : L) (τ : G) : τ • ∑ σ : G, σ • b = ∑ σ : G, σ • b := by
  simpa [Finset.smul_sum, mul_smul] using Equiv.sum_comp (Equiv.mulLeft τ) (· • b)

theorem exists_delta (h : wild G L = ⊥) (C1 : 1 < C) : ∃ t ∈ boundedTensors G L C, t 1 = 1 ∧ ∀ σ ≠ 1, t σ = 0 := by
  obtain ⟨C, C1, rfl⟩ : ∃ D : ℝ, 1 < D ∧ D ^ Fintype.card G = C :=
    ⟨_, Real.one_lt_rpow C1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero⟩
  clear C1
  have (σ : G) : ∃ t ∈ boundedTensors G L C, t 1 = 1 ∧ (σ ≠ 1 → t σ = 0) := by
    by_cases e : σ = 1
    · exact ⟨_, AddSubmonoid.subset_closure ⟨1, 1, by simpa using C1.le, rfl⟩, by simp [e]⟩
    obtain ⟨b, hb⟩ : ∃ b : L, C⁻¹ * ‖b‖ < ‖σ • b - b‖ := by
      by_contra! k
      exact e (h.le ((eventually_ge_nhds (inv_lt_one_of_one_lt₀ C1)).mono fun c l b => (k b).trans (by gcongr)))
    have b0 : 0 < ‖σ • b - b‖ := lt_of_le_of_lt (by positivity) hb
    rw [inv_mul_lt_iff₀ (by positivity), ← inv_mul_lt_iff₀' b0] at hb
    refine ⟨_, add_mem (AddSubmonoid.subset_closure ⟨(σ • b - b)⁻¹ * σ • b, 1, by simpa [norm_act] using hb.le, rfl⟩)
      (AddSubmonoid.subset_closure ⟨(σ • b - b)⁻¹, -b, by simpa using hb.le, rfl⟩), ?_, by simp⟩
    simp [← sub_eq_add_neg, ← mul_sub, norm_pos_iff.1 b0]
  choose t m t1 t0 using this
  exact ⟨_, prod_mem_ten .univ m, by simp [t1], fun σ h => by rw [Finset.prod_apply]; exact Finset.prod_eq_zero (Finset.mem_univ σ) (t0 σ h)⟩

theorem exists_trace (h : wild G L = ⊥) (C1 : 1 < C) : ∃ e : L, ‖e‖ ≤ C ∧ ∑ σ : G, σ • e = 1 := by
  obtain ⟨t, m, t1, t0⟩ := exists_delta h C1
  have k : 1 ≤ ‖∑ σ, t σ‖ := by rw [Fintype.sum_eq_single 1 t0, t1, norm_one]
  clear t1 t0
  induction m using AddSubmonoid.closure_induction with
  | zero => norm_num at k
  | add s t _ _ a b => exact (le_max_iff.1 (k.trans ((congrArg _ Finset.sum_add_distrib).trans_le (norm_add_le_max _ _)))).elim a b
  | mem _ m =>
    obtain ⟨a, b, l, rfl⟩ := m
    rw [← Finset.mul_sum, norm_mul] at k
    have b0 : ∑ σ : G, σ • b ≠ 0 := fun e => by norm_num [e] at k
    refine ⟨(∑ σ : G, σ • b)⁻¹ * b, le_trans ?_ l, by simp only [smul_mul', smul_inv'', smul_trace, ← Finset.mul_sum, inv_mul_cancel₀ b0]⟩
    rw [norm_mul, norm_inv]; gcongr; rwa [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 b0)]

theorem perf_up (p1 : ‖(p : L)‖ < 1) (h : wild G L = ⊥) (P : Perf p G L) : ∀ᶠ c in 𝓝 (1 : ℝ), ∀ x : L, ∃ y : L, ‖y ^ p - x‖ ≤ c * ‖x‖ := by
  obtain ⟨c, c1, pc, c0, P⟩ := near_one P p1
  obtain ⟨C, C1, lt⟩ := ((((continuous_pow p).tendsto (1 : ℝ)).const_mul c).eventually_lt_const (u := 1) (by simpa)).exists_gt
  obtain ⟨t, m, t1, t0⟩ := exists_delta h C1
  filter_upwards [eventually_ge_nhds lt] with d hd x
  have C0 : 0 ≤ C ^ p := by positivity
  have r0 := mul_nonneg C0 (norm_nonneg x)
  obtain ⟨s, y, hs, hy⟩ : ∃ (s : G → L) (y : L), (∀ σ, (t σ, s σ) ∈ roots pc C0) ∧ (y, ∑ σ, s σ * σ • x) ∈ roots pc r0 := by
    clear t1 t0
    induction m using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, 0, fun _ => zero_mem _, by simp [Prod.mk_zero_zero]⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨s, y, a, b⟩, s', y', a', b'⟩ := And.intro a b
      exact ⟨s + s', y + y', fun σ => add_mem (a σ) (a' σ), by simpa [add_mul, Finset.sum_add_distrib] using add_mem b b'⟩
    | mem _ m =>
      obtain ⟨a, b, l, rfl⟩ := m
      have l (σ : G) : ‖(a * σ • b) ^ p‖ ≤ C ^ p := by rw [norm_pow, norm_mul, norm_act]; gcongr
      have l' : ‖∑ σ : G, (a * σ • b) ^ p * σ • x‖ ≤ _ := norm_sum_le_of_forall_le_of_nonneg r0 fun σ _ => norm_mul_le_of_le (l σ) (norm_act σ x).le
      obtain ⟨y, -, k⟩ := P _ (smul_trace (b ^ p * x))
      replace k := norm_mul_le_of_le (le_refl ‖a ^ p‖) k
      rw [mul_left_comm, ← norm_mul] at k
      simp only [mul_sub, Finset.mul_sum, smul_mul', smul_pow', ← mul_assoc, ← mul_pow] at k
      exact ⟨fun σ => (a * σ • b) ^ p, a * y, fun σ => ⟨l σ, by simp only [sub_self, norm_zero]; positivity⟩, (root_le c1 k).trans l', k.trans (by gcongr)⟩
  refine ⟨y, (usub hy.2 (norm_sum_le_of_forall_le_of_nonneg (s := .univ) (by positivity)
    fun σ _ => (norm_mul_le_of_le (hs σ).2 (norm_act σ x).le).trans (mul_assoc ..).le) ?_).trans (by rw [← mul_assoc]; gcongr)⟩
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_single (f := fun σ => t σ ^ p * σ • x) 1 fun σ h => by simp [t0 σ h, hp.out.ne_zero], t1, one_smul]; ring

open Polynomial in
theorem coeff_le {ι : Type} (s : Finset ι) {z : ι → L} (h : ∀ i, ‖z i‖ = ‖b‖) (n : ℕ) :
    ‖(∏ i ∈ s, (X - Polynomial.C (z i))).coeff n * b ^ n‖ ≤ ‖b‖ ^ s.card := by
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp [coeff_one]
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    cases n with
    | zero => rw [mul_coeff_zero, mul_assoc]; exact norm_mul_le_of_le (by simp [h]) (ih 0)
    | succ n => rw [coeff_X_sub_C_mul]; exact usub (norm_mul_le_of_le (le_refl ‖b‖) (ih n)) (norm_mul_le_of_le (h i).le (ih (n + 1)))

open Polynomial MulSemiringAction in
theorem wild_quot : wild (G ⧸ wild G L) (Fix L (wild G L)) = ⊥ := by
  classical
  refine eq_bot_iff.2 (QuotientGroup.forall_mk.2 fun σ h => (QuotientGroup.eq_one_iff σ).2 ?_)
  show ∀ᶠ c in _, _
  filter_upwards [((continuous_pow (Fintype.card (wild G L))).tendsto' (1 : ℝ) 1 (one_pow _)).eventually h,
    eventually_all.2 fun τ : wild G L => τ.2, eventually_gt_nhds one_pos] with c h w c0 b
  refine not_lt.1 fun lt => (pow_lt_pow_left₀ lt (by positivity) (Fintype.card_ne_zero (α := wild G L))).not_ge ?_
  have : ‖σ • (charpoly (wild G L) b).eval b - (charpoly (wild G L) b).eval (σ • b)‖ = ‖σ • b - b‖ ^ Fintype.card (wild G L) := by
    rw [MulSemiringAction.eval_charpoly, smul_zero, zero_sub, norm_neg, charpoly_eq, eval_prod, norm_prod]
    refine Finset.prod_eq_pow_card fun τ _ => ?_
    have := ((norm_sub_rev _ _).trans_le (w τ b)).trans_lt lt
    simpa [Subgroup.smul_def] using (norm_add_eq_max_of_norm_ne_norm this.ne').trans (max_eq_left this.le)
  rw [← this, eval_eq_sum_range, eval_eq_sum_range, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => ?_
  have k : ‖σ • (charpoly (wild G L) b).coeff n - _‖ ≤ _ * ‖(charpoly (wild G L) b).coeff n‖ := h ⟨_, smul_coeff_charpoly b n⟩
  rw [smul_mul', smul_pow', ← sub_mul, ← smul_pow']
  refine (norm_mul_le_of_le k (norm_act _ _).le).trans ?_
  rw [mul_assoc, ← norm_mul, mul_pow]; gcongr; exact coeff_le _ (fun τ : wild G L => norm_act τ.1 b) n

instance instIsIsometricSMulSubtypeMemSubgroup (N : Subgroup G) : IsIsometricSMul N L := ⟨fun σ => isometry_smul L σ.1⟩

variable [FaithfulSMul G L]

theorem wild_dvd (p1 : ‖(p : L)‖ < 1) {σ : G} (w : σ ∈ wild G L) {n : ℕ} (e : σ ^ n = 1) (co : p.Coprime n) : σ = 1 := by
  obtain ⟨c, c1, pc, c0, w⟩ := near_one ((Finset.range n).eventually_all.2 fun i _ => pow_mem w i) p1
  refine eq_of_smul_eq_smul fun b : L => by_contra fun ne => c1.not_ge ?_
  rw [one_smul, ← sub_eq_zero] at ne
  have := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => w i hi (σ • b - b)
  simp only [smul_sub, ← mul_smul, ← pow_succ] at this
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (σ ^ · • b), e, pow_zero, sub_self, zero_sub, norm_neg, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, norm_mul] at this
  obtain ⟨u, v, e⟩ := co.isCoprime
  simpa using norm_le_of_eq_add (x := 1) (norm_mul_le_of_le (norm_intCast_le_one L u) pc)
    (norm_mul_le_of_le (norm_intCast_le_one L v) (le_of_mul_le_mul_right this (norm_pos_iff.2 ne))) (by simpa using congrArg (Int.cast (R := L)) e.symm)

theorem exists_char (h : IsPGroup p G) [Nontrivial G] : ∃ χ : G →* ℂ_[p]ˣ, χ ≠ 1 ∧ χ ^ p = 1 := by
  have := h.isNilpotent
  obtain ⟨σ, -, hσ⟩ := SetLike.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial G)
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ_[p] (a := .of σ) (mt (QuotientGroup.eq_one_iff σ).1 hσ)
  obtain ⟨n, hn⟩ := h.exists_card_eq
  by_contra! H
  have (n : ℕ) : χ.comp Abelianization.of ^ p ^ n ≠ 1 := by
    induction n with
    | zero => exact fun e => hχ (by simpa using DFunLike.congr_fun e σ)
    | succ n ih => exact fun e => H _ ih ((pow_mul _ _ _).symm.trans e)
  exact this n (MonoidHom.ext fun τ => by rw [MonoidHom.pow_apply, ← map_pow, ← hn, pow_card_eq_one', map_one]; rfl)

theorem purity (p1 : ‖(p : L)‖ < 1) (ι : ℂ_[p] →+* L) (hι : ∀ (σ : G) c, σ • ι c = ι c) (P : Perf p G L) : wild G L = ⊥ := by
  classical
  replace P : Perf p (wild G L) L := (perf_up (p := p) (by rwa [← Fix.norm_val, map_natCast]) (wild_quot (G := G) (L := L))
    (Eventually.mono P fun c P x hx => by
      obtain ⟨y, hy, k⟩ := P (Fix.val x) fun σ => congrArg Fix.val (hx σ)
      exact ⟨⟨y, (hy ·.1)⟩, QuotientGroup.forall_mk.2 fun σ => Fix.val.injective (hy σ), k⟩)).mono
    fun c P x hx => (P ⟨x, hx⟩).elim fun y h => ⟨y.1, y.2, h⟩
  refine (wild G L).bot_or_nontrivial.resolve_right fun _ => ?_
  obtain ⟨χ, χ1, χp⟩ := exists_char (p := p) (G := wild G L) fun σ => by
    obtain ⟨k, n, h, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos σ.1).ne' p hp.out.ne_one
    exact ⟨k, Subtype.ext (wild_dvd p1 (pow_mem σ.2 _) (by rw [Subgroup.coe_pow, ← pow_mul, ← e, pow_orderOf_eq_one]) (hp.out.coprime_iff_not_dvd.2 h))⟩
  obtain ⟨σ, hσ⟩ := DFunLike.ne_iff.1 χ1
  obtain ⟨z, z1, zp, fix⟩ : ∃ z : wild G L →* L, z σ ≠ 1 ∧ (∀ τ, z τ ^ p = 1) ∧ ∀ σ τ : wild G L, σ • z τ = z τ :=
    ⟨ι.toMonoidHom.comp ((Units.coeHom _).comp χ), fun e => hσ (Units.ext (ι.injective (e.trans ι.map_one.symm))),
      fun τ => by simpa using congrArg (fun χ : _ →* ℂ_[p]ˣ => ι (χ τ)) χp, fun σ _ => hι σ _⟩
  obtain ⟨b, hb⟩ : ∃ b : L, ∑ τ, z τ⁻¹ * τ • b ≠ 0 := by
    by_contra! H
    simpa using Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom L L).comp (fun τ : wild G L => MulDistribMulAction.toMonoidHom L τ)
      fun _ _ e => eq_of_smul_eq_smul (α := L) (DFunLike.congr_fun e)) (z ·⁻¹) (funext fun b => by simpa using H b) 1
  have e (σ : wild G L) : σ • ∑ τ, z τ⁻¹ * τ • b = z σ * ∑ τ, z τ⁻¹ * τ • b := by
    rw [Finset.smul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (.mulLeft σ) _ _ fun τ => ?_
    rw [smul_mul', fix, ← mul_assoc, mul_comm (z σ), ← z.map_mul, Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_right, mul_smul]
  have := norm_cyc (n := p - 1) (ζ := z σ)
  rw [Nat.sub_add_cancel hp.out.pos] at this
  exact (kummer p1 P (σ := σ) σ.2 (fun τ => by rw [smul_pow', e, mul_pow, zp, one_mul]) (e σ)
    (this (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (zp σ) z1)))).not_gt (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 z1)) (norm_pos_iff.2 hb))

end ArtinSoluble.L.BerkovichSpaces.Tr
