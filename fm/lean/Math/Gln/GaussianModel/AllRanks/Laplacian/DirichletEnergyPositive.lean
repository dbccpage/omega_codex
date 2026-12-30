import Gln.GaussianModel.AllRanks.Laplacian.SpikeCount
import Gln.GaussianModel.AllRanks.Laplacian.ExactPotentials

noncomputable section
namespace Grand.Laplace
open Set Filter Topology Pointwise Space CappedLatticeSystems Stage

theorem Space.approx_two {Ω : Space} {O} {M : Bool → Ω.Op} (m : ∀ e, Ω.Mean O (M e)) (F : List (Bool → C(Ω.X, ℝ))) {ε : ℝ} (p : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℝ) (a : ι → Ω.A) (σ : ι → Bool), (∀ i, 0 < m i) ∧ ∑ i, m i = 2 ∧ (∀ i, a i ∈ O) ∧
      ∀ f ∈ F, ∀ x, |∑ i, m i * f (σ i) (a i +ᵥ x) - ∑ e, (M e • f e) x| ≤ ε := by
  choose ι _ m a pos one mem l using fun e => (m e).approx (F.map (· e)) (half_pos p)
  refine ⟨Σ e, ι e, inferInstance, fun i => m _ i.2, fun i => a _ i.2, (·.1), fun _ => pos .., by simp [Fintype.sum_sigma, one], fun _ => mem .., fun f i x => ?_⟩
  rw [Fintype.sum_sigma, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun e _ => l e _ (List.mem_map_of_mem i) x).trans_eq (by simp; ring))

theorem Stage.Weil.exists_overlap {Ω : Stage} {K ε S} (w : Ω.Weil K ε) (G : Ω.Good S) (P : Bool → Ω.A) {r : ℝ} (p : 0 < r) :
    ∀ᶠ j in atTop, ∀ ν, Ω.Good ν → ∃ κ₀ : C(Ω.X, ℝ), (∀ x, (S • κ₀) x ≤ r) ∧ ∀ k, ∃ κ₁ : C(Ω.X, ℝ), (∀ x, (ν • κ₁) x ≤ r) ∧ (∀ x, 0 ≤ (κ₀ + κ₁) x) ∧
      ∀ e e' a x, min (w.w (P e) k x - w.w (P e) j x) (w.w (P e') k (a +ᵥ x) - w.w (P e') j (a +ᵥ x)) ≤ (κ₀ + κ₁) (Ω.pt a) := by
  obtain ⟨C, c, H⟩ := w.ultra (bounded_of_compact (finite_range P).isCompact)
  let κ (t l) := ∑ e : Bool × Bool, (2 * C : ℝ) • Ω.T (P e.1 - P e.2) • Ω.peak t l
  have small {S} (G : Ω.Good S) : ∃ t, ∀ l x, (S • κ t l) x ≤ r := (G (r / (8 * C)) (by positivity)).imp fun t h l x => by
    simp only [κ, Finset.smul_sum, smul_comm S, ContinuousMap.sum_apply, ContinuousMap.smul_apply, T_apply, smul_eq_mul]
    exact (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h ..) (by positivity)).trans_eq (by simp; field_simp; ring)
  have big (t l e e') (x : Ω.X) : (2 : ℝ) * C * Ω.peak t l ((P e - P e') +ᵥ x) ≤ κ t l x := by
    rw [ContinuousMap.sum_apply]
    exact Finset.single_le_sum (f := fun e : Bool × Bool => 2 * C * max (Ω.c l ((P e.1 - P e.2) +ᵥ x) - t) 0) (fun _ _ => by positivity) (Finset.mem_univ (e, e'))
  have κ0 (t l x) : 0 ≤ κ t l x := le_trans (by rw [peak_apply]; positivity) (big t l true true x)
  obtain ⟨t, a⟩ := small G
  filter_upwards [H t] with j H ν G
  obtain ⟨s, b⟩ := small G
  choose l H using H
  refine ⟨_, a (l (2 * C * |s - t|)), fun k => ?_⟩
  obtain ⟨E, bd⟩ := w.bounded k
  refine ⟨_, b (l E), fun x => add_nonneg (κ0 ..) (κ0 ..), fun e e' a x => le_trans ?_ (add_le_add (big _ _ e e' _) (big _ _ e e' _))⟩
  have h (r) := H r _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ k (P e - P e' + a) (-P e +ᵥ x)
  simp only [vadd_vadd, add_neg_cancel, zero_vadd, show P e' + (P e - P e' + a + -P e) = a by abel] at h
  simp only [peak_apply, vadd_pt]
  have v := h E
  rw [min_eq_left (min_le_of_left_le (by linarith [bd (P e) x, w.nonneg (P e) j x]))] at v
  have n (y) : 0 ≤ C * max y 0 := by positivity
  generalize Ω.pt (P e - P e' + a) = y at h v
  have : max (Ω.c (l E) y - t) 0 ≤ max (Ω.c (l E) y - s) 0 + |s - t| := max_le (by linarith [le_abs_self (s - t), le_max_left (Ω.c (l E) y - s) 0]) (by positivity)
  obtain u | u := min_le_iff.1 (h (2 * C * |s - t|)) <;>
    linarith [n (Ω.c (l E) y - s), n (Ω.c (l (2 * C * |s - t|)) y - t), mul_le_mul_of_nonneg_left this c.le]

namespace Setting
variable {Ω : Setting} {p : C(Ω.X, ℝ)} {φ : Bool → C(Ω.X, ℝ)} {δ η t : ℝ}

theorem count (δ0 : 0 < δ) (η0 : 0 < η) (le : ∀ e x, φ e x ≤ 1) (low : ∀ x, 0 < φ true x → p x ≤ t - 6 * δ) (high : ∀ x, 0 < φ false x → t + 6 * δ ≤ p x) :
    ∃ K ∈ 𝓝 0, ∃ ε > 0, ∀ (w : Ω.Weil K ε) (P : Bool → Ω.A) B S (M : Bool → Ω.Op), Ω.Bounded B → Ω.Good S → Ω.Mean B S → (∀ σ, Ω.Mean B (M σ)) →
      (∀ᶠ j in atTop, ‖(M true - M false) • S • ((w.w (P true) j).fn - (w.w (P false) j).fn) - p‖ ≤ δ) →
      ∑ σ, ((M σ * S) • Ω.pull (Ω.scale (-1)) (∑ e, Ω.T (P (σ == e)) • φ e)) Ω.zero ≤ 2 + 3 * η := by
  obtain ⟨ε, ε0, H⟩ := Ω.finite_count δ0 η0
  obtain ⟨U, u, cU, sU⟩ := exists_mem_nhds_isClosed_subset ((eventually_near_pt p δ0 0).and (eventually_ne_nhds (pt_ne 0)))
  refine ⟨_, tendsto_tor (continuous_pt.tendsto 0 (eventually_mem_nhds_iff.2 u)), ε, ε0, fun w P B S M bB good mS mM close => ?_⟩
  have r0 : 0 < ε * η / 320 := by positivity
  obtain ⟨j, close, stable, lap⟩ := (close.and ((w.stable (U := U) (bounded_of_compact (finite_range P).isCompact)
    (mem_nhdsSet_iff_forall.2 (forall_mem_image.2 fun _ h => h))).and (w.exists_overlap good P r0))).exists
  obtain ⟨B₀, n₀, b₀⟩ := Ω.exists_bounded
  have b₁ := b₀.add (bB.add bB)
  obtain ⟨C, top⟩ := w.top_le (b₁.neg.near_inf (b₁.near_inf ((bounded_of_compact (finite_range (-P ·)).isCompact).near_inf
    (cU.compl_mem_nhds fun h => (sU h).2 rfl))))
  obtain ⟨l, tt⟩ := (w.eventually_one_le_top_superlevel (C + 1)).exists
  let f (σ) := (w.w (P σ) j).fn - (w.w (P !σ) j).fn
  obtain ⟨ν, mν, gν⟩ := exists_good (inter_mem n₀ ((eventually_near p δ0).and (eventually_all.2 fun e =>
    (eventually_near (f e) (half_pos δ0)).and (eventually_near ((w.w (P e) j).fn - (w.top l).fn) (half_pos ε0)))))
  obtain ⟨κ₀, k₀, lap⟩ := lap ν gν
  obtain ⟨ι, _, m, a, σ, m0, m2, mem, ap⟩ := approx_two (fun σ => (mM σ).mul mS)
    [f, fun _ => ν • κ₀, fun σ => Ω.pull (Ω.scale (-1)) (∑ e, Ω.T (P (σ == e)) • φ e)] (lt_min δ0 (lt_min r0 η0))
  simp only [List.forall_mem_cons, le_min_iff] at ap
  obtain ⟨E, bd⟩ := w.bounded j
  obtain ⟨k, jk, trap⟩ := ((eventually_ge_atTop j).and (eventually_all.2 fun i => w.trap (δ / m i + E))).exists
  obtain ⟨κ₁, k₁, κ0, lap⟩ := lap k
  obtain ⟨y, q, near, q0, energy, meet⟩ := mν.exists_sample (μ := fun i : ι × Bool => m i.1) (a := (a ·.1)) (fun i => (m0 _).le) κ0
    (mul_pos (show (0 : ℝ) < 10 by simp) r0) fun x => by
      have u (e) : ((M e * S) • ν • κ₀) x ≤ ε * η / 320 := by rw [mul_smul, smul_comm S]; exact (mM e).le fun _ _ => mν.le fun _ _ => k₀ _
      have v := Finset.univ.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (k₁ (a i +ᵥ x)) (m0 i).le
      have := (abs_le.1 (ap.2.1 x).2.1).2
      rw [← Finset.sum_mul, m2] at v
      simp only [Fintype.sum_prod_type_right, Fintype.sum_bool, smul_add, ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib] at this ⊢
      linarith [u true, u false]
  have := Classical.decEq ι
  let pot (i) := ∑ j : ι × Bool, m j.1 * q i j
  let G : Finset (ι × Bool) := {i | 0 < φ i.2 (Ω.pt (P (σ i.1 == i.2) + -a i.1)) ∧ ∀ e, pot (i.1, e) ≤ ε}
  let v (k) (i : ι × Bool) := w.w (P (σ i.1 == i.2)) k + Ω.W.plain 0 (if i.2 then 0 else t / 2)
  have ev (k i x) : v k i x = w.w (P (σ i.1 == i.2)) k x + if i.2 then 0 else t / 2 := rfl
  have := H ι m (fun i => y i + a i.1) (v j) (v k) (w.top l) G {x | ∃ z ∈ B₀ + (B + B), ∃ e, -P e +ᵥ z +ᵥ x ∈ U} q m0 m2
    (by rw [Weight.deg, w.top_sys]; exact w.degree_le) (by simp [v, w.w_sys, w.top_sys]) (by simp [v, w.w_sys, w.top_sys])
    (fun i x => by simpa only [ev, add_le_add_iff_right] using w.mono _ x jk) (fun ⟨i, e⟩ g s x lt => ?good)
    (fun i => (trap i.1 _).trans (le_add_of_le_of_nonneg (Weight.capturedWeight_mono _ fun x h => ?trap) le_rfl))
    (fun i => tt.trans (Weight.capturedWeight_mono _ fun x h ⟨z, b, e, n⟩ => ?top)) (fun i x => ?near) q0 (fun i g => (Finset.mem_filter.1 g).2.2) fun i i' n e e' x => ?meet
  case trap => simp only [mem_ofPred, ev] at h ⊢; linarith [bd (P (σ i.1 == i.2)) x]
  case top => linarith [h.out, top l x fun h => h _ (neg_mem_neg.2 (add_mem_add (near i).1 (mem i.1))) z b _ ⟨e, rfl⟩ n]
  case near =>
    have h (s) := abs_le.1 (((near (i.1, s)).2.2 (σ i.1 == i.2)).2 (a i.1 +ᵥ x))
    simp only [ContinuousMap.sub_apply, ev, add_vadd, abs_le] at h ⊢
    constructor <;> linarith [(h true).1, (h true).2, (h false).1, (h false).2]
  case meet =>
    simp only [ContinuousMap.sub_apply, ev, add_sub_add_right_eq_sub]
    obtain h | h := meet i i' n
    · simpa only [vadd_vadd, sub_add_cancel, min_comm] using (lap (σ e'.1 == e'.2) (σ e.1 == e.2) _ ((y i' + a i'.1) +ᵥ x)).trans h
    simpa only [vadd_vadd, sub_add_cancel] using (lap (σ e.1 == e.2) (σ e'.1 == e'.2) _ ((y i + a i.1) +ᵥ x)).trans h
  case good =>
    have o : -P (σ i == e) +ᵥ (y (i, s) + a i) +ᵥ x ∈ U := by_contra fun n => lt.not_ge (by
      simpa only [ev, vadd_neg_vadd, add_le_add_iff_right] using stable _ ⟨σ i == e, rfl⟩ k _ n)
    refine ⟨⟨_, add_mem_add (near _).1 (mem i), _, o⟩, ?_⟩
    have h₁ := abs_le.1 ((sU o).1 (P (σ i == e) + -a i))
    rw [vadd_vadd, vadd_vadd, add_zero, show P (σ i == e) + -a i + -P (σ i == e) + (y (i, s) + a i) = y (i, s) by abel] at h₁
    have h₂ := abs_le.1 ((near (i, s)).2.1 x)
    have h₃ := abs_le.1 ((ContinuousMap.abs_le_norm _ x).trans close)
    have h₄ := abs_le.1 (ap.1 x).1
    have h₅ : |∑ i, m i * (f (σ i) (y (i, true) +ᵥ a i +ᵥ x) - f (σ i) (a i +ᵥ x))| ≤ (∑ i, m i) * (δ / 2) := (Finset.abs_sum_le_sum_abs ..).trans <| by
      rw [Finset.sum_mul]; gcongr with i; rw [abs_mul, abs_of_pos (m0 i)]; exact mul_le_mul_of_nonneg_left (((near _).2.2 _).1 _) (m0 i).le
    simp only [f, Fintype.sum_bool, Bool.not_true, Bool.not_false, smul_sub, sub_smul, mul_smul, ContinuousMap.sub_apply, mul_sub, Finset.sum_sub_distrib,
      m2, abs_le] at h₃ h₄ h₅
    have h₆ := (Finset.mem_filter.1 g).2.1
    simp only [ev, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, m2, add_vadd]
    cases e <;> simp only [Bool.not_true, Bool.not_false, beq_true, beq_false, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_mul, m2] at h₁ h₆ ⊢
    · linarith [high _ h₆, h₁.1, h₂.2, h₃.1, h₄.1, h₅.1]
    linarith [low _ h₆, h₁.2, h₂.1, h₃.2, h₄.2, h₅.2]
  have markov (i : ι × Bool) : m i.1 * φ i.2 (Ω.pt (P (σ i.1 == i.2) + -a i.1)) ≤ (if i ∈ G then m i.1 else 0) + (∑ e, m i.1 * pot (i.1, e)) / ε := by
    have n (e) : 0 ≤ m i.1 * pot (i.1, e) := mul_nonneg (m0 _).le (Finset.sum_nonneg fun _ _ => mul_nonneg (m0 _).le (q0 ..))
    have z := div_nonneg (Finset.univ.sum_nonneg fun e _ => n e) ε0.le
    have o := mul_le_of_le_one_right (m0 i.1).le (le i.2 (Ω.pt (P (σ i.1 == i.2) + -a i.1)))
    split_ifs with g
    · linarith
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall, not_lt, not_le] at g
    obtain g | ⟨e, g⟩ := g
    · linarith [mul_nonpos_of_nonneg_of_nonpos (m0 i.1).le g]
    linarith [(le_div_iff₀ ε0).2 ((mul_le_mul_of_nonneg_left g.le (m0 i.1).le).trans (Finset.single_le_sum (fun e _ => n e) (Finset.mem_univ e)))]
  have s := Finset.univ.sum_le_sum fun i _ => markov i
  rw [Finset.sum_add_distrib, Fintype.sum_ite_mem, ← Finset.sum_div] at s
  have e : (∑ i : ι × Bool, ∑ e, m i.1 * pot (i.1, e)) / ε ≤ η := by
    change ∑ i, _ * pot i ≤ _ at energy
    simp only [div_le_iff₀ ε0, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, m2] at energy ⊢; linarith
  have c : ∑ i, m i * Ω.pull (Ω.scale (-1)) (∑ e, Ω.T (P (σ i == e)) • φ e) (a i +ᵥ Ω.zero) =
      ∑ i : ι × Bool, m i.1 * φ i.2 (Ω.pt (P (σ i.1 == i.2) + -a i.1)) := by simp [Fintype.sum_prod_type, mul_add]
  linarith [(abs_le.1 (ap.2.2.1 Ω.zero).2.2).1]

def half (S : Ω.Op) (b : Ω.A) (Q Q' : Ω.Op) (g : C(Ω.X, ℝ)) : ℝ := (star (Q * S) • g) Ω.zero + (star (Q' * S) • Ω.T b • g) Ω.zero

theorem threshold {S Q Q' : Ω.Op} {B b} (mS : Ω.Mean B S) (bB : Ω.Bounded B) (good : Ω.Good S) (m : Ω.Mean univ Q) (m' : Ω.Mean univ Q')
    (lim : Tendsto ((Q - Q') • ·) (fine S b) (𝓝 p)) (δ0 : 0 < δ) (le : ∀ e x, φ e x ≤ 1) (low : ∀ x, 0 < φ true x → p x ≤ t - 6 * δ)
    (high : ∀ x, 0 < φ false x → t + 6 * δ ≤ p x) : half S b Q Q' (φ true) + half S b Q' Q (φ false) ≤ 2 := by
  have := fine_neBot mS good b
  refine le_of_forall_pos_le_add fun η η0 => ?_
  obtain ⟨K, k, ε, ε0, H⟩ := count δ0 (div_pos η0 three_pos) le low high
  obtain ⟨F, near, w, t⟩ := (((tendsto_iff_norm_sub_tendsto_zero.1 lim).eventually_lt_const δ0).and
    (q := fun F => ∃ w : Ω.Weil K ε, Tendsto (S • w.dipole b ·) atTop (𝓝 F)) ⟨K, k, ε, ε0, fun w _ t => ⟨w, t⟩⟩).exists
  have bd {Q} (m : Ω.Mean univ Q) : Q ∈ closure {Q | ∃ B, Ω.Bounded B ∧ Ω.Mean B Q} := m.mem isClosed_closure
    (Convex.closure fun _ ⟨_, b, m⟩ _ ⟨_, b', m'⟩ _ _ u v e => ⟨_, b.union b', convex_mean (m.mono subset_union_left) (m'.mono subset_union_right) u v e⟩)
    fun a _ => subset_closure ⟨{a}, bounded_of_compact isCompact_singleton, mean_T rfl⟩
  let Z := {q : Ω.Op × Ω.Op | ‖(q.1 - q.2) • F - p‖ < δ → half S b q.1 q.2 (φ true) + half S b q.2 q.1 (φ false) ≤ 2 + η}
  have cl : IsClosed Z :=
    isClosed_imp (isOpen_lt (by fun_prop) (by fun_prop)) (isClosed_le (by simp only [half, star_mul', mul_smul]; fun_prop) (by fun_prop))
  suffices (Q, Q') ∈ Z from this near
  refine cl.closure_subset (map_mem_closure₂ (f := Prod.mk) continuous_id (bd m) (bd m') ?_)
  rintro Q ⟨_, a, m⟩ Q' ⟨_, a', m'⟩ (near : ‖(Q - Q') • F - p‖ < δ)
  have := H w (cond · 0 b) _ S (cond · Q Q') ((a.union a').union bB) good (mS.mono subset_union_right)
    (Bool.forall_bool.2 ⟨m'.mono fun _ h => .inl (.inr h), m.mono fun _ h => .inl (.inl h)⟩)
    (by simpa only [cond, Weil.dipole] using ((t.const_smul (Q - Q')).sub_const p).norm.eventually_le_const near)
  simp only [half, star_smul_eq, pull_apply, scale_zero]
  simp at this; linarith

theorem charge_nonneg {P : Ω.Op} (c : IsExactPotential P p) (t : ℝ) : 0 ≤ (P • ((p - .const _ t) ⊔ 0)) Ω.zero := by
  obtain ⟨S, B, b, _, mS, bB, good, ⟨c, c0, Q, Q', m, m', rfl⟩, lim, rfl⟩ := c
  let μ := half S b
  let g (t : ℝ) := (p - .const _ t) ⊔ 0
  have step (t δ) (δ0 : 0 < δ) : μ Q Q' (g (t + δ)) - μ Q' Q (g (t + δ + 13 * δ)) ≤ μ Q Q' (g t) - μ Q' Q (g (t + 13 * δ)) := by
    let φ (e : Bool) := cond e (.const _ 1 - δ⁻¹ • (g t - g (t + δ))) (δ⁻¹ • (g (t + 13 * δ) - g (t + δ + 13 * δ)))
    suffices μ Q Q' (φ true) + μ Q' Q (φ false) ≤ 2 by
      simp only [μ, half, φ, cond, smul_sub, smul_comm (_ : Ω.Op) δ⁻¹, (mean_T (mem_univ b)).const, (m.mul mS).star.const, (m'.mul mS).star.const,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul] at this ⊢
      exact le_of_mul_le_mul_left (by linarith) (inv_pos.2 δ0)
    exact threshold (p := c⁻¹ • p) (φ := φ) (t := c⁻¹ * (t + 7 * δ)) (δ := c⁻¹ * δ) mS bB good m m'
      (by simpa only [smul_assoc, inv_smul_smul₀ c0.ne'] using lim.const_smul c⁻¹) (by positivity)
      (fun e x => by cases e <;> simp [φ, g, inv_mul_le_one₀, δ0, -sup_le_iff] <;> (clear * - δ0; grind))
      (fun x h => by
        have : p x ≤ t + δ := by simp [φ, g, inv_mul_lt_one₀, δ0] at h; clear * - δ0 h; grind
        exact (mul_le_mul_of_nonneg_left this (inv_pos.2 c0).le).trans_eq (by ring))
      fun x h => by
        have : t + 13 * δ ≤ p x := by simp [φ, g, δ0] at h; clear * - δ0 h; grind
        exact (mul_le_mul_of_nonneg_left this (inv_pos.2 c0).le).trans_eq' (by ring)
  have all (δ) (δ0 : 0 < δ) : μ Q' Q (g (t + 13 * δ)) ≤ μ Q Q' (g t) := by
    obtain ⟨n, h⟩ := Archimedean.arch (‖p‖ - t) δ0
    induction n generalizing t with
    | succ n ih => linarith [step t δ δ0, ih (t + δ) (by rw [succ_nsmul] at h; linarith)]
    | zero =>
      have z (s) (l : t ≤ s) : g s = 0 := by ext x; simp [g] at h ⊢; linarith [p.apply_le_norm x]
      simp [z t le_rfl, z (t + 13 * δ) (by linarith), μ, half]
  have cg : Continuous g := continuous_sup_fn (continuous_const.sub ContinuousMap.continuous_const') 0
  have cμ : Continuous fun δ => μ Q' Q (g (t + 13 * δ)) := by clear_value g; simp only [μ, half]; fun_prop
  have := le_of_tendsto ((cμ.tendsto 0).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := Ioi 0) all)
  rw [mul_zero, add_zero] at this
  refine (mul_nonneg c0.le (sub_nonneg.2 this)).trans_eq ?_
  simp only [μ, half, g, star_mul', star_smul, star_trivial, star_sub, mul_smul, smul_assoc, sub_smul, smul_sub, one_smul, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  ring

end Grand.Laplace.Setting
