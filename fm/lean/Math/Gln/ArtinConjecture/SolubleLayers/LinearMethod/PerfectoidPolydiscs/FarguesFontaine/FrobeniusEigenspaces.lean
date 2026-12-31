import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.TeichmullerDigits
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}
  {P : Per U r} {t a b δ l : ℝ} {u v w y ξ : P.B} {x z : T} {j : ℕ}
namespace Per
open Set
variable {i : ℤ}

def ell (U : Unif p K) : ℝ := Real.log (p ^ U.f)
theorem one_lt_q (U : Unif p K) : 1 < p ^ U.f := Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt
theorem ell_pos (U : Unif p K) : 0 < ell U := Real.log_pos (mod_cast one_lt_q U)

theorem int_ind {R : ℤ → Prop} (h0 : R 0) (h : ∀ i, R (i + 1) ↔ R i) (i) : R i :=
  Int.induction_on i h0 (fun i => (h i).2) fun i k => (h _).1 (by simpa)

theorem mem_E : w ∈ P.E j ↔ P.φ w = U.π ^ j • w := Module.End.mem_eigenspace_iff
theorem mul_mem_E {k} (h : u ∈ P.E j) (h' : v ∈ P.E k) : u * v ∈ P.E (j + k) := by
  rw [mem_E] at *; rw [map_mul, h, h', smul_mul_smul_comm, pow_add]

theorem N_zpow : ∀ (i : ℤ) w, P.N t ((P.φ ^ i) w) = P.N (t + i * ell U) w := int_ind (by simp) fun i => by
  conv_rhs => rw [P.φ.surjective.forall]
  simp [zpow_add_one, P.N_φ, add_mul, add_assoc, ell]

theorem zpow_E (h : w ∈ P.E j) : ∀ i : ℤ, (P.φ ^ i) w = (U.π ^ j) ^ i • w := int_ind (by simp) fun i => by
  rw [zpow_add_one, AlgEquiv.mul_apply, mem_E.1 h, map_smul, zpow_add_one₀ (pow_ne_zero _ U.ne), mul_comm, mul_smul,
    smul_right_inj (pow_ne_zero _ U.ne)]

theorem N_E (h : w ∈ P.E j) (t : ℝ) (n : ℕ) : P.N (t + n * ell U) w = (‖U.π‖ ^ j) ^ n * P.N t w := by
  rw [← Int.cast_natCast, ← N_zpow, zpow_E h]; simp [N_smul]

theorem exists_ge (U : Unif p K) (a b : ℝ) : ∃ n : ℕ, a ≤ b + n * ell U :=
  (Archimedean.arch (a - b) (ell_pos U)).imp fun n h => by rw [nsmul_eq_mul] at h; linarith

theorem anti (h : w ∈ P.E j) (le : a ≤ t) : P.N t w ≤ P.N a w := by
  obtain ⟨n, ge⟩ := exists_ge U t a
  obtain ⟨s, c, -, D⟩ := exists_isTeichmullerDigits w a (a + n * ell U)
  obtain ⟨i, e⟩ := (D t ⟨le, ge⟩).1.dominant
  rw [← e]
  obtain k | k := le_total ‖c i‖ 1
  · refine le_trans ?_ ((D a ⟨le_rfl, le.trans ge⟩).1.le i)
    simp only [N_mon, P.NormTeichmuller]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' (by simp) k (by positivity) (by simpa)) (by positivity)
  · refine le_trans ?_ (((D _ ⟨le.trans ge, le_rfl⟩).1.le i).trans ((N_E h a n).trans_le
      (mul_le_of_le_one_left (by simp) (pow_le_one₀ (by simp) (pow_le_one₀ (by simp) U.lt.le)))))
    simp only [N_mon, P.NormTeichmuller]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le k (by simpa)) (by positivity)

theorem limit (t : ℝ) (R : ℕ → P.B → Prop) (l0 : 0 ≤ l) (l1 : l < 1) (δ0 : 0 ≤ δ) (hv : v ∈ P.E j) (h0 : R 0 v)
    (h : ∀ n v, R n v → ∃ u ∈ P.E j, P.N t u ≤ l ^ n * δ ∧ R (n + 1) (v + u)) :
    ∃ y ∈ P.E j, ∀ n, ∃ v, R n v ∧ P.N t (y - v) ≤ l ^ n * δ := by
  choose! u m le h using h
  obtain ⟨x, x0, e⟩ : ∃ x : ℕ → P.B, x 0 = v ∧ ∀ n, x (n + 1) = x n + u n (x n) :=
    ⟨Nat.rec v fun n v => v + u n v, rfl, fun _ => rfl⟩
  have I n : R n (x n) ∧ x n ∈ P.E j := by
    induction n with
    | zero => exact x0 ▸ ⟨h0, hv⟩
    | succ n ih => rw [e]; exact ⟨h _ _ ih.1, add_mem ih.2 (m _ _ ih.1)⟩
  obtain ⟨y, hy⟩ := P.complete x fun a => by
    obtain ⟨k, hk⟩ := exists_ge U t a
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one l0 l1).mul_const δ).div_const ((‖U.π‖ ^ j) ^ k)
    rw [zero_mul, zero_div] at this
    refine squeeze_zero (by simp) (fun n => ?_) this
    rw [e, add_sub_cancel_left, le_div_iff₀' (pow_pos (pow_pos (pi_pos U) _) _), ← N_E (m _ _ (I n).1)]
    exact (anti (m _ _ (I n).1) hk).trans (le _ _ (I n).1)
  refine ⟨y, mem_E.2 (sub_eq_zero.1 ?_), fun n => ⟨_, (I n).1, ?_⟩⟩
  · simpa using ge_of_tendsto' (b := P.N 0 (P.φ y - U.π ^ j • y)) ((hy (0 + ell U)).max ((hy 0).const_mul ‖U.π ^ j‖)) fun n => by
      rw [ell, ← P.N_φ, ← N_smul]
      exact gaussNorm_le_of_eq (gaussNorm_sub_le (le_max_left _ _) (le_max_right _ _)) (by simp [mem_E.1 (I n).2, smul_sub])
  refine (ge_of_tendsto ((hy t).max (tendsto_const_nhds (x := l ^ n * δ))) (eventually_atTop.2 ⟨n, fun k hk =>
    ntr (le_max_left _ _) (le_max_of_le_right ?_)⟩)).trans (max_le (by positivity) le_rfl)
  induction k, hk using Nat.le_induction with
  | base => simp; positivity
  | succ k hk ih => exact ntr (by grw [e, add_sub_cancel_left, le _ _ (I k).1, pow_le_pow_of_le_one l0 l1.le hk]) ih

open Polynomial in
theorem digit_near (h : P.N t (w ^ p ^ U.f - w) < 1) : ∃ k, P.N t (w - algebraMap K _ k) < 1 := by
  classical
  have m : (X ^ p ^ U.f - X : K[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one_lt_q U)
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq m ((card_roots' _).antisymm (by
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq K (one_lt_q U)]
    refine U.card_digits.ge.trans (le_trans ?_ (Multiset.toFinset_card_le _))
    exact (Nat.subtype_card _ fun x => by rw [Multiset.mem_toFinset, mem_roots m.ne_zero]; simp [sub_eq_zero]).le))
  by_contra! k
  suffices 1 ≤ P.N t (aeval w (X ^ p ^ U.f - X : K[X])) from h.not_ge (by simpa)
  rw [← this]
  exact Multiset.prod_induction (fun F : K[X] => 1 ≤ P.N t (aeval w F)) _ (fun _ _ a b => by simpa using one_le_mul_of_one_le_of_one_le a b)
    (by simp) (Multiset.forall_mem_map_iff.2 fun x _ => by simpa using k x)

theorem const_near (h : w ∈ P.E 0) (w0 : w ≠ 0) : ∃ k, P.N 0 (w - algebraMap K _ k) < P.N 0 w := by
  have C (a b : ℝ) : P.N a w ≤ P.N b w := let ⟨n, hn⟩ := exists_ge U b a; by simpa [N_E h] using anti h hn
  obtain ⟨s, c, c0, D⟩ := exists_isTeichmullerDigits w (-1) (ell U + 1)
  have m0 := left_mem_Icc.2 (ell_pos U).le
  have sub : Icc 0 (ell U) ⊆ Icc (-1) (ell U + 1) := Icc_subset_Icc (by simp) (by simp)
  have top {t i} (ht : t ∈ Icc 0 (ell U)) (e : P.N t (P.mon i (c i)) = P.N t w) : ‖U.π‖ ^ i = P.N 0 w := by
    have k a ha := (((D a ha).1.le i).trans (C a t)).trans e.ge
    simp only [N_mon, P.NormTeichmuller, mul_le_mul_iff_of_pos_left (zpow_pos (pi_pos U) i)] at k
    have : ‖c i‖ = 1 := le_antisymm
      (not_lt.1 fun l => (k (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).not_gt (Real.rpow_lt_rpow_of_exponent_lt l (by simp)))
      (not_lt.1 fun l => (k (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).not_gt (Real.rpow_lt_rpow_of_exponent_gt
        (norm_pos_iff.2 fun z => w0 (by simpa [z] using e.symm)) l (by simp)))
    simpa [N_mon, P.NormTeichmuller, this] using e.trans ((C t 0).antisymm (C 0 t))
  obtain ⟨i, e⟩ := (D 0 (sub m0)).1.dominant
  have near {t} (ht : t ∈ Icc 0 (ell U)) : P.N t (w - P.mon i (c i)) < P.N 0 w := by
    refine (norm_sub_lt_of_lt_of_lt (((P.N t).map_sub _ _).trans_lt ((D t (sub ht)).2.lt U.lt w0)) ?_).trans_le (C _ _)
    rw [← Finset.sum_erase_eq_sub (by_contra fun m => w0 (by simpa [c0 i m] using e.symm))]
    exact nsum' (by simpa) fun k hk => ((D t (sub ht)).1.le k).lt_of_ne fun e' => Finset.ne_of_mem_erase hk
      (zpow_right_injective₀ (pi_pos U) U.lt.ne ((top ht e').trans (top m0 e).symm))
  have I {u v} : P.N 0 (U.π ^ i • u - U.π ^ i • v) < P.N 0 w ↔ P.N 0 (u - v) < 1 := by
    rw [← smul_sub, N_smul, norm_zpow, top m0 e, mul_lt_iff_lt_one_right (by simpa)]
  have := near (t := 0 + ell U) (by simpa using m0)
  rw [ell, ← P.N_φ, map_sub, mem_E.1 h, pow_zero, one_smul, AbsoluteValue.map_sub, mon, map_smul, P.frobeniusTeichmuller, map_pow] at this
  obtain ⟨k, hk⟩ := digit_near (I.1 (norm_sub_lt_of_lt_of_lt this (near m0)))
  exact ⟨U.π ^ i * k, norm_sub_lt_of_lt_of_lt (near m0) (by rw [map_mul, ← Algebra.smul_def]; exact I.2 hk)⟩

theorem exists_const (h : w ∈ P.E 0) : ∃ k, algebraMap K _ k = w := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨k, hk⟩ := (LipschitzWith.of_le_add (f := fun k => P.N 0 (w - algebraMap K _ k)) fun a b => by
    rw [dist_eq_norm', ← P.N_const 0, RingHom.map_sub]; exact (P.N 0).sub_le _ _ _).continuous.exists_forall_le
    (tendsto_atTop_mono (fun k => by rw [← sub_eq_add_neg, ← P.N_const 0, AbsoluteValue.map_sub]; exact (P.N 0).le_sub _ _)
      (tendsto_atTop_add_const_right _ (-P.N 0 w) tendsto_norm_cocompact_atTop))
  refine ⟨k, by_contra fun ne => ?_⟩
  obtain ⟨k', lt⟩ := const_near (sub_mem h (mem_E.2 (by simp))) (sub_ne_zero.2 (Ne.symm ne))
  exact (hk (k + k')).not_gt (by rwa [map_add, ← sub_sub])

theorem Q_shift {k} (hy : y ∈ P.E k) (hw : w ∈ P.E j) (i : ℤ) (h : Q t y w = 0) : Q (t + i * ell U) y w = 0 := by
  have : Q (t + i * ell U) y w = Q t ((P.φ ^ i) y) ((P.φ ^ i) w) :=
    (P.φ ^ i).surjective.iInf_congr _ fun g => by rw [← N_zpow, map_sub (P.φ ^ i), map_mul (P.φ ^ i)]
  rw [this, zpow_E hy, zpow_E hw, Algebra.smul_def, Algebra.smul_def, Q_unit ((zpow_ne_zero _ (pow_ne_zero _ U.ne)).isUnit.map _)]
  exact ((quotientNorm_mul_le le_rfl h.le).trans_eq (mul_zero _)).antisymm Q_nonneg

theorem decay (U : Unif p K) (hj : j ≠ 0) {ρ ε : ℝ} (hρ : ρ < 1) (hε : 0 < ε) (a : ℝ) :
    ∃ s : Finset ℤ, ∀ i ∉ s, ∀ x ∈ Icc 0 ρ, ∀ t ≥ a, ‖U.π‖ ^ (-(i * j)) * x ^ Real.exp (t + i * ell U) ≤ ε := by
  obtain ⟨ρ', h, h1⟩ := exists_between (max_lt one_pos hρ)
  obtain ⟨h0, h⟩ := max_lt_iff.1 h
  have := ell_pos U
  have := neg_pos.2 (Real.log_neg (pi_pos U) U.lt)
  have s0 : 0 < j * -Real.log ‖U.π‖ / ell U := by positivity
  have L : Tendsto ((fun X : ℝ => X ^ (j * -Real.log ‖U.π‖ / ell U) * Real.exp (-(-Real.log ρ' * Real.exp a) * X)) ∘
      Real.exp ∘ fun i : ℤ => i * ell U) cofinite (𝓝 0) := by
    rw [Int.cofinite_eq]
    refine .sup (.comp (Continuous.tendsto' ((Real.continuous_rpow_const s0.le).mul (by fun_prop)) 0 0 ?_)
      (Real.tendsto_exp_atBot.comp ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const (ell_pos U))))
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (mul_pos (neg_pos.2 (Real.log_neg h0 h1)) (Real.exp_pos a))).comp
        (Real.tendsto_exp_atTop.comp (tendsto_intCast_atTop_atTop.atTop_mul_const (ell_pos U))))
    exact mul_eq_zero_of_left (Real.zero_rpow s0.ne') _
  refine ⟨(eventually_cofinite.1 (L.eventually (ge_mem_nhds hε))).toFinset, fun i hi x hx t ht => ?_⟩
  rw [Finite.mem_toFinset, mem_setOf_eq, not_not] at hi
  grw [Real.rpow_le_rpow hx.1 (hx.2.trans h.le) (Real.exp_pos _).le,
    Real.rpow_le_rpow_of_exponent_ge (z := Real.exp (a + i * ell U)) h0 h1.le (by simpa), ← hi]
  simp only [Function.comp, ← Real.exp_mul, ← Real.rpow_intCast, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos (pi_pos U), Real.exp_add]
  apply le_of_eq; push_cast; congr 2 <;> field_simp

variable [CharP T p] [PerfectRing T p]

def fr (U : Unif p K) (i : ℤ) : T ≃+* T := frobeniusEquiv T p ^ (U.f * i)
@[simp] theorem fr_zero : fr U 0 x = x := rfl
theorem fr_add (i k : ℤ) : fr U (i + k) x = fr U i (fr U k x) := by rw [fr, mul_add, zpow_add]; rfl
theorem fr_nat (n : ℕ) : fr U n x = x ^ (p ^ U.f) ^ n := by
  rw [fr, ← Nat.cast_mul, zpow_natCast, ← iterateFrobeniusEquiv_eq_pow, ← pow_mul]; rfl
theorem fr_succ : fr U (i + 1) x = fr U i x ^ p ^ U.f := by rw [add_comm, fr_add]; simpa using fr_nat (U := U) (x := fr U i x) 1
theorem term_eq : P.term j x i = P.mon (-(i * j)) (fr U i x) := rfl

theorem frobenius_zpow_teichmuller : ∀ i : ℤ, (P.φ ^ i) (P.tm x) = P.tm (fr U i x) := int_ind (by simp) fun i => by
  rw [fr_succ, ← P.frobeniusTeichmuller, add_comm, zpow_one_add, AlgEquiv.mul_apply, P.φ.injective.eq_iff]
theorem N_fr : P.N t (P.tm (fr U i x)) = P.N (t + i * ell U) (P.tm x) := by rw [← frobenius_zpow_teichmuller, N_zpow]

theorem sum_sub {f : ℤ → P.B} {s s' : Finset ℤ} (δ0 : 0 ≤ δ) (h : ∀ i ∉ s, P.N t (f i) ≤ δ) (le : s ≤ s') :
    P.N t (∑ i ∈ s', f i - ∑ i ∈ s, f i) ≤ δ := by
  rw [← Finset.sum_sdiff_eq_sub le]; exact gaussNorm_sum_le₂ δ0 fun i hi => h i (Finset.mem_sdiff.1 hi).2

theorem N_term : P.N t (P.term j x i) = ‖U.π‖ ^ (-(i * j)) * ‖x‖ ^ Real.exp (t + i * ell U) := by rw [term_eq, N_mon, N_fr, P.NormTeichmuller]

theorem sums_lam (hj : j ≠ 0) (h : ‖x‖ < 1) : P.Sums (P.term j x) (P.lam j x) := by
  have D (t) {ε} (hε : 0 < ε) : ∃ s₀ : Finset ℤ, ∀ s ≥ s₀, ∀ s' ≥ s₀, P.N t (∑ i ∈ s, P.term j x i - ∑ i ∈ s', P.term j x i) ≤ ε :=
    (decay U hj h hε t).imp fun s₀ k s hs s' hs' =>
      have k i hi := (N_term (P := P)).trans_le (k i hi ‖x‖ (by simp) t le_rfl)
      ntr (sum_sub hε.le k hs) (gaussNorm_sub_le_symm (sum_sub hε.le k hs'))
  have Z {I : Type} {F : Filter I} {f : I → P.B} {t} (h : ∀ ε > 0, ∀ᶠ i in F, P.N t (f i) ≤ ε) : Tendsto (fun i => P.N t (f i)) F (𝓝 0) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 (by simpa [abs_of_nonneg] using h)
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset ℤ))
  obtain ⟨w, hw⟩ := P.complete (fun n => ∑ i ∈ S n, P.term j x i) fun t => Z fun ε hε => by
    obtain ⟨s, k⟩ := D t hε
    filter_upwards [hS.eventually_ge_atTop s, ((tendsto_add_atTop_iff_nat 1).2 hS).eventually_ge_atTop s] with n a b using k _ b _ a
  refine Classical.epsilon_spec (p := P.Sums _) ⟨w, fun t => Z fun ε hε => ?_⟩
  obtain ⟨s, k⟩ := D t hε
  obtain ⟨n, a, e⟩ := ((hS.eventually_ge_atTop s).and ((hw t).eventually (ge_mem_nhds hε))).exists
  exact eventually_atTop.2 ⟨s, fun _ b => ntr e (k _ a _ b)⟩

theorem lam_uniform (hj : j ≠ 0) {ρ ε : ℝ} (hρ : ρ < 1) (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ s : Finset ℤ in atTop, ∀ (T : Type) [NormedField T] [IsUltrametricDist T] [CharP T p] [PerfectRing T p]
      (r : C.Rec.LF.O K →+* T) (P : Per U r) x, ‖x‖ ≤ ρ → ∀ t ≥ a, P.N t (P.lam j x - ∑ i ∈ s, P.term j x i) ≤ ε := by
  refine eventually_atTop.2 ((decay U hj hρ hε a).imp fun s₀ k s hs T _ _ _ _ r P x hx t ht => ?_)
  obtain ⟨s', le, e⟩ := ((eventually_ge_atTop s).and ((sums_lam (P := P) hj (hx.trans_lt hρ) t).eventually (ge_mem_nhds hε))).exists
  exact ntr e (sum_sub hε.le (fun i hi => N_term.trans_le (k i (fun m => hi (hs m)) _ ⟨norm_nonneg x, hx⟩ t ht)) le)

variable (P) in
theorem lam_mem (hj : j ≠ 0) (h : ‖x‖ < 1) : P.lam j x ∈ P.E j := by
  have S := sums_lam (P := P) hj h
  have e i : P.φ (P.term j x i) = U.π ^ j • P.term j x (i + 1) := by
    rw [term_eq, term_eq, mon, mon, map_smul, P.frobeniusTeichmuller, fr_succ, smul_smul, ← zpow_natCast U.π, ← zpow_add₀ U.ne]; congr 2; ring
  rw [mem_E, ← sub_eq_zero]
  simpa using ge_of_tendsto' (b := P.N 0 (P.φ (P.lam j x) - U.π ^ j • P.lam j x)) ((S (0 + ell U)).max (((S 0).const_mul ‖U.π ^ j‖).comp
    (tendsto_finset_image_atTop_atTop (i := (· - 1)) (j := fun i : ℤ => i + 1) fun i => by simp))) fun s => by
    rw [Function.comp, ell, ← P.N_φ, ← N_smul, Finset.sum_image (add_left_injective 1).injOn]
    exact gaussNorm_le_of_eq (gaussNorm_sub_le (le_max_left _ _) (le_max_right _ _)) (by simp [e, smul_sub, Finset.smul_sum])

theorem IsTeichmullerDigits.frob {c} (h : IsTeichmullerDigits (t + i * ell U) δ w c) : IsTeichmullerDigits t δ ((P.φ ^ i) w) fun k => fr U i (c k) :=
  ⟨fun k => by simpa only [← N_zpow, mon, map_smul, frobenius_zpow_teichmuller] using h.le k,
    by simpa only [← N_zpow, mon, map_sub, map_sum, map_smul, frobenius_zpow_teichmuller] using h.sum⟩

theorem sim_lam (h : w ∈ P.E 1) : ∃ x, ‖x‖ < 1 ∧ (x = 0 → w = 0) ∧ ∀ t, Sim t ‖U.π‖ (P.lam 1 x) w := by
  have z : P.lam 1 0 = 0 := by simpa [term_eq] using sums_lam (P := P) (x := 0) one_ne_zero (by simp) 0
  obtain rfl | w0 := eq_or_ne w 0
  · exact ⟨0, by simp [z, Sim]⟩
  obtain ⟨a, ha⟩ : ∃ a, P.N a w < 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 ((P.N 0).pos w0)) U.lt
    exact ⟨_, (N_E h 0 n).trans_lt (by rwa [pow_one, ← lt_div_iff₀ (by simpa)])⟩
  replace ha := Real.rpow_lt_one (by simp) ha (inv_pos.2 (Real.exp_pos a))
  obtain ⟨s₀, c, c0, D⟩ := exists_isTeichmullerDigits w 0 (ell U)
  obtain ⟨s, le, L⟩ := ((eventually_ge_atTop (s₀.image (-·))).and
    (lam_uniform (U := U) one_ne_zero ha (mul_pos (pi_pos U) ((P.N (ell U)).pos w0)) 0)).exists
  have cp := (s.isCompact_biUnion fun i _ => (isCompact_Icc (a := 0) (b := ell U)).image (continuous_add_const (i * ell U))).insert a
  obtain ⟨b, b', sub⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨cp.bddBelow, cp.bddAbove⟩
  obtain ⟨_, d, -, D'⟩ := exists_isTeichmullerDigits w b b'
  have hx : ‖d 0‖ ≤ P.N a w ^ (Real.exp a)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by simp) (by simp) (Real.exp_pos a), ← P.NormTeichmuller, ← zero_mon]; exact (D' a (sub (.inl rfl))).1.le 0
  have S (t) (ht : t ∈ Icc 0 (ell U)) : Sim t ‖U.π‖ (P.lam 1 (d 0)) w := by
    refine ntr ((L T r P _ hx t ht.1).trans (by gcongr; exact anti h ht.2)) (ntr ?_ (D t ht).2)
    rw [Finset.sum_of_injOn (s := s₀) (t := s) (g := fun i => P.mon (-i) (c (-i))) (-·) neg_injective.injOn
      (fun i hi => le (Finset.mem_image_of_mem _ hi)) (fun i _ m => by rw [c0 _ (by simpa using m), mon_zero]) (by simp), ← Finset.sum_sub_distrib]
    refine gaussNorm_sum_le₂ (by positivity) fun i hi => ?_
    have := (D' (t + i * ell U) (sub (.inr (mem_iUnion₂.2 ⟨i, hi, t, ht, rfl⟩)))).1.frob.mul (-i) 1
    rw [← N_zpow, ← map_mul, show P.mon (-i) 1 * (P.φ ^ i) w = w by simp [zpow_E h, mon, zpow_ne_zero i U.ne]] at this
    simpa [term_eq] using this.unique (D t ht).1 (-i)
  refine ⟨d 0, hx.trans_lt ha, fun e => by simpa [e, z] using ((S 0 ⟨le_rfl, (ell_pos U).le⟩).eq U.lt).symm, fun t => ?_⟩
  obtain ⟨i, hi, -⟩ := existsUnique_sub_zsmul_mem_Ico (ell_pos U) t 0
  have := (S (t - i * ell U) (by simpa using Ico_subset_Icc_self hi)).smul ((U.π ^ 1) ^ i)
  rwa [← zpow_E h, ← zpow_E (P.lam_mem one_ne_zero (hx.trans_lt ha)), Sim, ← map_sub, N_zpow, N_zpow, sub_add_cancel] at this

theorem lam_lin (x1 : ‖x‖ < 1) (h : P.N a (P.tm (x ^ (p ^ U.f - 1))) = ‖U.π‖) (hi : t + i * ell U ∈ Ico a (a + ell U)) :
    ∃ u, IsUnit u ∧ ∃ l < 1, Sim t l (P.lam 1 x) (u * P.lin (-fr U i (x ^ (p ^ U.f - 1)))) := by
  have q := one_lt_q U
  have lp := ell_pos U
  have pp := pi_pos U
  have x0 : x ≠ 0 := ne_zero_pow (by omega) (break_ne h)
  have succ k : fr U k x * fr U k (x ^ (p ^ U.f - 1)) = fr U (k + 1) x := by rw [fr_succ, map_pow, mul_pow_sub_one (by omega)]
  obtain ⟨u, hu⟩ : ∃ u : ℤ → ℝ, ∀ k, P.N t (P.term 1 x k) = u k := ⟨_, fun _ => rfl⟩
  have pos k : 0 < u k := by rw [← hu, N_term]; positivity
  have step (k : ℤ) : u (k + 1) = u k * ‖U.π‖ ^ (Real.exp (t + k * ell U - a) - 1) := by
    rw [← hu, ← hu, term_eq, term_eq, N_mon, N_mon, ← succ, map_mul, map_mul, N_fr (x := x ^ _), gaussNorm_teichmuller_eq_rpow (t + k * ell U) a, h,
      Real.rpow_sub_one pp.ne']
    simp only [Nat.cast_one, mul_one, zpow_neg, zpow_add_one₀ pp.ne']; ring
  have up (k) (le : k + 1 ≤ i) : u k < u (k + 1) := by
    rw [step]; rify at le
    exact lt_mul_of_one_lt_right (pos k) (Real.one_lt_rpow_of_pos_of_lt_one_of_neg pp U.lt (by simp; nlinarith [hi.2]))
  have down (k) (le : i + 1 ≤ k) : u (k + 1) < u k := by
    rw [step]; rify at le
    exact mul_lt_of_lt_one_right (pos k) (Real.rpow_lt_one pp.le U.lt (by simp; nlinarith [hi.1]))
  have mid : u (i + 1) ≤ u i := (step i).trans_le (mul_le_of_le_one_right (pos i).le (Real.rpow_le_one pp.le U.lt.le (by simpa using hi.1)))
  have rest k : u k ≤ u i := Int.inductionOn' k i le_rfl
    (fun k le ih => le.eq_or_lt.elim (fun e => e ▸ mid) fun l => (down k l).le.trans ih)
    fun k le ih => (up (k - 1) (by omega)).le.trans (by simpa)
  refine ⟨P.mon (-(i + 1)) (fr U i x), isUnit_mon (by simpa), sim_of_lt (lt_of_lt_of_le (b := u i) ?_ ?_)⟩
  · obtain ⟨s, le, e⟩ := ((eventually_ge_atTop {i, i + 1}).and ((sums_lam (P := P) one_ne_zero x1 t).eventually (gt_mem_nhds (pos i)))).exists
    refine norm_sub_lt_of_lt_of_lt e (norm_sub_lt_of_lt_of_lt (v := ∑ k ∈ {i, i + 1}, P.term 1 x k) ?_ (lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left (pos i) U.lt)))
    · rw [← Finset.sum_sdiff_eq_sub le]
      refine nsum' (pos i) fun k hk => ?_
      obtain l | l : k + 1 ≤ i ∨ i + 1 ≤ k - 1 := by simp at hk; omega
      · rw [hu]; exact (up k l).trans_le (rest _)
      · simpa [hu] using (down _ l).trans_le (rest _)
    · rw [← hu, term_eq, mon] at mid
      refine gaussNorm_le_of_eq (gaussNorm_sub_le_symm (norm_smul_teichmuller_add_sub_le (z := -fr U (i + 1) x) mid (by simpa [N_smul, P.NormTeichmuller] using mid))) ?_
      rw [lin, mul_sub, mon_mul, mon_mul, mul_neg, succ]; simp [term_eq, mon, -zpow_neg]
  · rw [map_mul, N_lin]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_left _ _) (by simp))
    simp only [← hu, term_eq, N_mon, Nat.cast_one, mul_one, zpow_neg, zpow_add_one₀ pp.ne']; field_simp

end Per
end ArtinSoluble.L.BerkovichSpaces.Far
