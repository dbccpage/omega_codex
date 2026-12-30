import Gln.GaussianModel.AllRanks.Variety.FreePolytopes
import Gln.GaussianModel.AllRanks.Variety.Mixture

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)

variable {K F Ω E : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F] [AddCommGroup E] [Module ℚ E] {d : ℕ}

structure Model (X : Pads K E) where
  K' : Type
  [field : OpField K']
  j : UltraPower K late →ₒ K'
  ρ : X.Lim →+* K'
  S : Set GaussianFoundations.Site
  ambient : IsAmbient j ρ S
  pivots (z : K') : Lies (range odd) z → ∃ e, e * e = e ∧ Lies (range odd) e ∧ ‖e‖ = ‖z‖ ∧ ‖e * z‖ = ‖z‖ ∧ ∀ s, Commute e (ρ s)
  interpolates {κ : Type} [Fintype κ] (V : κ → X.F) {n : ℕ} : 0 < n → ∃ q : κ → K, (∀ Λ > 0, excess K Λ (range V) ∅ ≤ ((n : ℝ)⁻¹ + Λ⁻¹) * ∑ a, ‖q a‖) ∧
    ∀ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) → Pairwise (Disjoint on fun k => g k '' S) → ∀ x : κ → K',
      (∀ k, ∑ a, g k • ρ (UltraPower.diag late (V a * emb K X.F (q a))) * x a = 0) → ∀ a, ρ (UltraPower.diag late (emb K X.F (q a))) * x a = 0
  Γ : (Val E → ℝ) → Submodule K'ᵐᵒᵖ (ℕ → K')
  generators (D : Val E → ℝ) : ∃ s : Finset (ℕ → K'), .span K'ᵐᵒᵖ s = Γ D ∧ ∀ ξ ∈ s, Lies S ξ
  smul_mem {D D' : Val E → ℝ} {s ξ} : s ∈ X.𝒜 D → ξ ∈ Γ D' → (fun k => ρ s * ξ k) ∈ Γ (D + D')
  rank (D : Val E → ℝ) : Rk (Γ D) ⊥ = .ofReal (X.vol D)
  injective (D : Val E → ℝ) : ∃ m, ∀ ξ ∈ Γ D, (∀ k < m, ξ k = 0) → ξ = 0
  exact {D : Val E → ℝ} : IsPolytope D → ∀ φ : E, Γ (fun G => D G + max (G φ) 0) ⊓ Γ (fun G => D G + max (-G φ) 0) = Γ D ∧
    Γ (fun G => D G + max (G φ) 0) ⊔ Γ (fun G => D G + max (-G φ) 0) = Γ fun G => D G + |G φ|

attribute [instance] Model.field

variable {j : K →ₒ Ω} {p : ℕ → F →ₒ Ω} {N κ : ℕ}

def regroup : 𝔖 := exists_assoc.choose

theorem regroup_smul (s : F) : regroup • ev (ev s) = ev s ∧ regroup • ev (od s) = od (ev s) ∧ regroup • od s = od (od s) := exists_assoc.choose_spec s

variable (p N) in
def eval (a : ℕ → Ω) : F →+ Ω := .mk' (fun z => ∑ l ∈ .range N, od (a l) * regroup • p l z) (by simp [mul_add, Finset.sum_add_distrib])

theorem eval_apply (a : ℕ → Ω) (z) : eval p N a z = ∑ l ∈ .range N, od (a l) * regroup • p l z := rfl

theorem IsGeneric.eval_mul (h : IsGeneric j p) (a z c) : eval p N a (z * emb K F c) = eval p N a z * regroup • j c := by
  simp [eval_apply, h.const, Finset.sum_mul, mul_assoc]

variable (p) in
theorem exists_dvd_eval (a : ℕ → Ω) (w : F) {M} (l : M ≤ N) : ∃ y : Ω, ‖y‖ ≤ M * ‖w‖ + ∑ l ∈ .Ico M N, ‖a l‖ ∧ ∀ z, w ∣ z → y ∣ eval p N a z := by
  obtain ⟨y, d, n⟩ := exists_dvd_all (.range N) fun l => od (a l) * regroup • p l w
  rw [← Finset.sum_range_add_sum_Ico _ l] at n
  refine ⟨y, n.trans (add_le_add (by grw [rank_mul_le_right]; simp) (by grw [rank_mul_le_left]; simp)), ?_⟩
  rintro _ ⟨x, rfl⟩; exact Finset.dvd_sum fun l m => (d l m).trans ⟨regroup • p l x, by simp [mul_assoc]⟩

theorem IsGeneric.exists_arrangement (h : IsGeneric j p) (z : 0 < κ) (le : κ ≤ N) {A : ℕ → Set F} (f : ∀ t, (A t).Finite) {m : ℕ → ℕ} (pos : ∀ t, 0 < m t)
    {T : Finset ℕ} (small : ∑ t ∈ T, rankAt p (.range N) (A t) / κ / m t ≤ 1) (sum : ∑ t ∈ T, (m t : ℝ)⁻¹ ≤ 1) :
    ∃ (e : ℕ → Ω) (a : ℕ → ℕ → ℕ → Ω), IsWeights N e ∧ (∑ l ∈ .range N, ‖e l‖ = 1) ∧ (∀ l < N, ‖e l‖ ≤ 2 / κ) ∧
      (∀ t k, ∀ M ≤ N, ∑ l ∈ .Ico M N, ‖(e * a t k) l‖ ≤ rankAt p (.range N) (A t) / κ - rankAt p (.range M) (A t) / κ) ∧ ∀ t ∈ T,
        .ofReal (rankAt p (.range N) (A t) / κ) ≤ Rk (span Ωᵐᵒᵖ ((fun s (k : Fin (m t)) => eval p N (e * a t k) (cut K F κ * s)) '' (ev '' (od '' A t)))) ⊥ := by
  choose x mem zero idem rk using fun t => exists_pivots (X := values p (A t)) (Submodule.fg_span ((f t).image _))
  let big (s : Ω) := ev s * od (j (corner K κ))
  have nb s : ‖big s‖ = ‖s‖ / κ := by simp [big, (evenEmbedding_apart_oddEmbedding ..).rank_mul, corner_spec.2, div_eq_mul_inv]
  replace rk t M : rankAt p (.range M) (A t) / κ = ∑ l ∈ .range M, ‖big (x t l l)‖ := by
    simp only [nb, ← Finset.sum_div, ← rk]
    rw [show beyond Ω M = (LinearMap.funLeft Ωᵐᵒᵖ Ω (Subtype.val : Finset.range M → ℕ)).ker by ext; simp [funext_iff], ← Rk.map_bot, values,
      Submodule.map_span, image_image]; rfl
  let u l := ∑ t ∈ T, ‖big (x t l l)‖ / m t
  replace small : ∑ l ∈ .range N, u l ≤ 1 := Finset.sum_comm.trans_le (by simpa only [rk, Finset.sum_div] using small)
  have spare := div_nonneg (sub_nonneg.2 small) N.cast_nonneg
  have total : ∑ l ∈ .range N, (u l + (1 - ∑ l ∈ .range N, u l) / N) = 1 := by simp [Finset.sum_add_distrib, mul_div_cancel₀, (z.trans_le le).ne']
  obtain ⟨e, w, ne⟩ := exists_weights Ω (fun l => add_nonneg (by positivity) spare) total
  have this t l : ∃ b a : ℕ → Ω, t ∈ T → l < N → ∑ k ∈ .range (m t), b k * (e l * a k * big (x t l l)) = big (x t l l) := by
    by_cases! h : t ∈ T ∧ l < N
    · simp only [h, true_imp_iff]
      refine exists_sum_factor (pos t) ((div_le_iff₀' (by simpa using pos t)).1 ?_)
      exact ne l h.2 ▸ le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun t => ‖big (x t l l)‖ / m t) (fun _ _ => by positivity) h.1) spare
    · exact ⟨0, 0, fun a b => absurd (h a) b.not_ge⟩
  choose b a eq using this
  refine ⟨e, fun t k l => a t l k * big (x t l l), w, total ▸ Finset.sum_congr rfl fun l i => ne l (by simpa using i), fun l i => ?_, fun t k M l => ?_, fun t i => ?_⟩
  · rw [ne l i, ← one_add_one_eq_two, add_div]
    refine add_le_add ?_ (by gcongr; exact sub_le_self _ (by positivity))
    grw [← sum, Finset.sum_div]
    exact Finset.sum_le_sum fun t _ => by grw [nb, GaussianFoundations.Laurent.rank_le_one, div_right_comm, one_div]
  · rw [rk, rk, ← Finset.sum_Ico_eq_sub _ l]
    exact Finset.sum_le_sum fun _ _ => (rank_mul_le_right (e _) _).trans (rank_mul_le_right ..)
  let B : (Fin (m t) → Ω) →ₗ[Ωᵐᵒᵖ] ℕ → Ω := .pi fun l => comb Ω fun k => if l < N then od (b t l k * e l) else 0
  let g : (ℕ → Ω) →+ ℕ → Ω := .mk' (fun v l => if l < N then od (big (x t l l * v l)) else 0) fun _ _ => by ext; simp [big, add_mul, mul_add, ite_add_ite]
  refine le_trans ?_ (((le_Rk_triangular (fun l => g (x t l)) (fun l => ?_) (fun l k h => by simp [g, big, zero t l k h]) N).trans
    (Rk.map_left B ..).le).trans (Rk.anti_right bot_le))
  · exact ENNReal.ofReal_le_ofReal (rk t N ▸ Finset.sum_le_sum fun l i => by simp [g, Finset.mem_range.1 i, idem])
  refine span_le.2 ?_ (map_mem_span (od.comp (ev (F := Ω))) g (fun c v => by ext; simp [g, big, mul_assoc, ((commute_evenEmbedding_oddEmbedding c _).map od).eq]) (mem t l))
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  refine ⟨_, subset_span ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, rfl⟩, funext fun l => ?_⟩
  by_cases c : l < N
  · have this a z : od (e l) * eval p N (e * a) z = od (e l * a l) * regroup • p l z := by
      rw [eval_apply, Finset.mul_sum, Finset.sum_eq_single_of_mem l (by simpa) fun k i n => by simp [← mul_assoc, ← map_mul, w.mul l c k (by simpa using i), n.symm]]
      simp [← mul_assoc, ← map_mul, w.mul l c l c]
    have val : regroup • p l (cut K F κ * ev (od s)) = od (big (p l s)) := by simp [big, regroup_smul, h.const, (commute_evenEmbedding_oddEmbedding ..).eq]
    have mul u v : big (u * v) = big u * big v := by simp only [big, (commute_evenEmbedding_oddEmbedding v _).symm.mul_mul_mul_comm, ← map_mul, corner_spec.1]
    simp only [B, g, c, LinearMap.pi_apply, comb_apply, ite_true, op_smul_eq_mul, AddMonoidHom.mk'_apply, map_mul od (b ..), mul_assoc (od (b ..)), this, val, mul]
    conv_rhs => rw [← eq t l i c]
    simp [Finset.sum_range, Finset.sum_mul, mul_assoc]
  · simp [B, g, c]

namespace Pads

variable (X : Pads K E) {p : ℕ → X.F →ₒ Ω} {D : Val E → ℝ} {v : ℝ}

theorem tendsto_rankAt (h : IsGeneric j p) (s : IsStable K late X.κ (X.pad D) v) (z : 0 < v) :
    Tendsto (fun q : ℕ × ℕ => rankAt p (.range (X.κ q.2 * (q.1 + 1))) (X.pad D q.2) / X.κ q.2) iteratedPairUltrafilter (𝓝 v) := by
  have pos i : (0 : ℝ) < X.κ i := by simpa using X.κ_pos i
  simp only [tendsto_order, eventually_pair_iff_eventually_eventually]
  refine ⟨fun a l => ?_, fun a l => .of_forall fun n => (s.dimLe (n + 1) (by positivity) _ (half_pos (sub_pos.2 l))).mono fun i k => ?_⟩
  · filter_upwards [Nat.hyperfilter_le_atTop (((tendsto_one_div_add_atTop_nhds_zero_nat.add_const v⁻¹).mul_const a).eventually_lt_const (u := 1)
      (by simpa [inv_mul_lt_one₀ z]))] with n k
    filter_upwards [(s v z).eventually_const_lt (lt_of_lt_of_eq k (by simp [z.ne']))] with i k
    refine lt_of_mul_lt_mul_left (k.trans_le ((h.le (B := .range (X.κ i * (n + 1))) (by simpa using (X.κ_pos i).ne') (X.finite_pad ..)
      (mul_pos (pos i) z)).trans_eq ?_)) (by positivity)
    simp; ring
  · grw [h.rankAt_le]; simp only [Finset.card_range]; push_cast; rw [mul_assoc, mul_div_cancel_left₀ _ (pos i).ne']; linarith

structure Bounded (ψ : K →+* Ω) (f : ℕ × ℕ → X.F →+ Ω) : Prop where
  mul (q z c) : f q (z * emb K X.F c) = f q z * ψ c
  small : ∀ ε > 0, ∃ δ > 0, ∀ᶠ q in iteratedPairUltrafilter, ∀ w, X.κ q.2 * ‖w‖ ≤ δ → ∃ y, ‖y‖ ≤ ε ∧ ∀ z, w ∣ z → y ∣ f q z

variable {X} {ψ : K →+* Ω}

theorem Bounded.exists_hom {f} (h : X.Bounded ψ f) :
    ∃ φ : X.Amb →+ Values Ω, ∀ z, φ (Ambient.mk K _ _ z) = .mk iteratedPairUltrafilter fun q => f q (cut K X.F (X.κ q.2) * z q) := by
  refine ⟨QuotientAddGroup.lift _ ((UltraPower.mk iteratedPairUltrafilter).toAddMonoidHom.comp (.mk' (fun z q => f q (cut K X.F (X.κ q.2) * z q))
    fun _ _ => by ext; simp [mul_add])) fun z m => (UltraPower.mk_eq_zero _).2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_), fun _ => rfl⟩
  obtain ⟨c, one, k⟩ := exists_trim (fun q : ℕ × ℕ => X.κ_pos q.2) fun _ : Unit => Ambient.mk_eq_zero.2 m
  obtain ⟨δ, d, l⟩ := h.small _ (half_pos p)
  filter_upwards [k δ d, l, ((UltraPower.mk_eq_mk _).1 ((map_one _).trans one.symm)).eventually_le_const (half_pos p)] with q k l e
  obtain ⟨y, n, d⟩ := l _ (k ())
  obtain ⟨x, d⟩ := d _ dvd_rfl
  rw [← mul_assoc, h.mul] at d
  rw [mem_closedBall_zero_iff, ← add_halves ε]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le ((rank_mul_le_left y x).trans n)
    ((rank_mul_le_right (f q (cut K X.F (X.κ q.2) * z q)) _).trans ((norm_hom ψ _).trans_le e)))
  simp [← d, mul_sub]

theorem Axioms.le_Rk_image (h : X.Axioms) {m} {f : Fin m → _} (b : ∀ k, X.Bounded ψ (f k)) {φ : X.Amb → Fin m → Values Ω} {r : ℕ × ℕ → ℝ}
    (e : ∀ z k, φ (Ambient.mk K _ _ z) k = .mk iteratedPairUltrafilter fun q => f k q (cut K X.F (X.κ q.2) * z q)) (lim : Tendsto r iteratedPairUltrafilter (𝓝 v))
    (l : ∀ᶠ q in iteratedPairUltrafilter, .ofReal (r q) ≤ Rk (span Ωᵐᵒᵖ ((fun s k => f k q (cut K X.F (X.κ q.2) * s)) '' (ev '' (od '' X.pad D q.2)))) ⊥) :
    .ofReal v ≤ Rk (span (Values Ω)ᵐᵒᵖ (φ '' X.space D)) ⊥ := by
  obtain ⟨t, y, mem, small, sp⟩ := Ambient.exists_finset (fun _ => (X.finite_pad ..).image _) (h.dimLe D).choose_spec
  have rk := tendsto_rk_mk iteratedPairUltrafilter fun k (z : t) q => f k q (cut K X.F (X.κ q.2) * z.1 q)
  refine (ENNReal.ofReal_le_of_le_toReal (le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto lim (rk.add_const ε) ?_)).trans
    (Rk.mono_left (Mx.img_le.2 fun z => subset_span ⟨_, (X.space_eq D).ge (Ambient.mk_mem (mem z z.2)), funext (e z)⟩))
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt p m
  have k k : ∀ᶠ q in iteratedPairUltrafilter, ∃ x, ‖x‖ ≤ η ∧ ∀ z, cut K X.F (X.κ q.2) * ev (y q) ∣ z → x ∣ f k q z :=
    let ⟨δ, d, l⟩ := (b k).small η p; (l.and (small δ d)).mono fun _ h => h.1 _ ((mul_norm_cut_le _).trans h.2)
  filter_upwards [l, sp, eventually_all.2 k] with q l sp k
  choose x n d using k
  let g : X.F →+ Fin m → Ω := .mk' (fun s k => f k q (cut K X.F (X.κ q.2) * s)) fun _ _ => by ext; simp [mul_add]
  have semi (c : K) s : g (op c • s) = op (ψ c) • g s := by ext k; simp [g, ← mul_assoc, (b k).mul]
  let M := Mx.img (.of fun k (z : t) => f k q (cut K X.F (X.κ q.2) * z.1 q))
  have := (Rk_image_le (Y' := M ⊔ .pi univ fun k => img (x k)) ψ g semi _ fun _ m => by
    obtain ⟨u, i, w, j, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add]
    refine Submodule.add_mem_sup (span_le.2 ?_ (map_mem_span ψ g semi i)) fun k _ => mem_img.2 (d k _ j)
    rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact Mx.col_mem (.of fun k (z : t) => f k q (cut K X.F (X.κ q.2) * z.1 q)) ⟨z, m⟩).trans sp.le
  replace l := l.trans ((Rk.triangle ..).trans (add_le_add this (Rk.sup_le_add ..)))
  grw [zero_add, Mx.Rk_pi_bot, Finset.sum_le_card_nsmul _ _ (.ofReal η) fun k _ => (Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (n k)),
    ← ENNReal.ofReal_nsmul, Finset.card_fin, nsmul_eq_mul, lt.le, ENNReal.ofReal_le_iff_le_toReal (by simp), ENNReal.toReal_add_le] at l
  rwa [ENNReal.toReal_ofReal (by linarith)] at l

theorem copy_mem_Γ {g : 𝔖} (a : ∀ i, g • cut K X.F (X.κ i) = cut K X.F (X.κ i)) (b : ∀ i, ∀ s ∈ X.base i, g • ev (od s) = ev (od s)) {z}
    (m : Ambient.mk K _ _ z ∈ X.Γ D) : Ambient.mk K _ _ (g • z) ∈ X.Γ D := by
  simp only [Γ, Submodule.mem_iInf, space_eq] at m ⊢
  refine fun t p => Ambient.mk_mem_of_near fun ε q => (Ambient.exists_of_mem (m t p) q).mono fun i ⟨w, m, l⟩ =>
    ⟨g • w, Submodule.span_mono ?_ (copy_mem_span g m), le_of_eq_of_le ?_ l⟩
  · rintro _ ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨s, m, rfl⟩, ?_⟩
    obtain ⟨_, ⟨φ, -, rfl⟩, s, m, rfl⟩ := m
    simp [X.smul_x, b _ s m]
  · rw [size, size, eq_comm, ← excess_copy g]; simp [a, smul_sub]

end Pads

set_option maxHeartbeats 400000 in
theorem nonempty_model (X : Variety K E d) : Nonempty (Model X.toPads) := by
  classical
  obtain ⟨Ω, _, j, p, h⟩ : ∃ (Ω : Type) (_ : OpField Ω) (j : K →ₒ Ω) (p : ℕ → X.F →ₒ Ω), IsGeneric j p := exists_generic X.F (.id K)
  let B (t : ℕ) := (((t + 1 : ℕ) : ℚ) : ℝ) • X.H
  choose v v0 stable using fun t : ℕ => X.axioms.stable (t + 1 : ℕ) (by positivity)
  have lim t := X.tendsto_rankAt (D := B t) h (stable t) (v0 t)
  choose m lt using fun t => exists_nat_gt (2 ^ (t + 1) * (v t + 1))
  have pos t : 0 < m t := Nat.cast_pos.1 (lt_trans (by have := v0 t; positivity) (lt t))
  let T (q : ℕ × ℕ) := {t ∈ Finset.range q.1 | rankAt p (.range (X.κ q.2 * (q.1 + 1))) (X.pad (B t) q.2) / X.κ q.2 ≤ v t + 1}
  have sum q {r : ℕ → ℝ} (l : ∀ t ∈ T q, r t ≤ v t + 1) : ∑ t ∈ T q, r t / m t ≤ 1 :=
    (Finset.sum_le_sum fun t i => by have := v0 t; grw [l t i, ← (lt t).le]; exact le_of_eq (by field_simp; ring)).trans
      (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two' 1))
  choose e a w total light tail big using fun q : ℕ × ℕ => h.exists_arrangement (X.κ_pos q.2) (Nat.le_mul_of_pos_right _ q.1.succ_pos)
    (fun t => X.finite_pad (B t) q.2) pos (sum q fun t i => (Finset.mem_filter.1 i).2) (by simpa using sum q (r := 1) fun t _ => by simp [(v0 t).le])
  let ψ := (MulSemiringAction.toRingHom 𝔖 Ω regroup).comp j.toRingHom
  have bdd t k : X.Bounded ψ fun q => eval p (X.κ q.2 * (q.1 + 1)) (e q * a q t k) := ⟨fun _ _ _ => h.eval_mul .., fun ε z => by
    obtain ⟨n, l⟩ := (eventually_pair_iff_eventually_eventually.1 ((lim t).eventually_const_le (sub_lt_self _ (div_pos z three_pos)))).exists
    refine ⟨ε / 3 / (n + 1), by positivity, ?_⟩
    filter_upwards [tendsto_snd_pairFilter.eventually l, (lim t).eventually_le_const (lt_add_of_pos_right _ (div_pos z three_pos)),
      tendsto_fst_pairFilter.eventually (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))] with q l u i x s
    have le : X.κ q.2 * (n + 1) ≤ X.κ q.2 * (q.1 + 1) := by gcongr
    refine (exists_dvd_eval p _ x le).imp fun y h => ⟨h.1.trans ?_, h.2⟩
    rw [le_div_iff₀ (by positivity)] at s
    grw [tail q t k _ le]; push_cast; linarith⟩
  choose φ hφ using fun c : ℕ => (bdd c.unpair.1 c.unpair.2).exists_hom
  let Φ : X.Amb →+ ℕ → Values Ω := .pi φ
  let Ψ := (MulSemiringAction.toRingHom 𝔖 (Values Ω) regroup).comp (UltraPower.map iteratedPairUltrafilter j).toRingHom
  have semi : ∀ (c : Values K) ξ, Φ (op c • ξ) = op (Ψ c) • Φ ξ := by
    simp [(UltraPower.mk_surjective iteratedPairUltrafilter).forall, (Ambient.mk_surjective K _ _).forall, funext_iff, Φ, Ψ, Ambient.op_smul, hφ, ← mul_assoc, h.eval_mul,
      ← map_mul (UltraPower.mk iteratedPairUltrafilter), Pi.mul_def]
  obtain ⟨ρ, hρ⟩ := exists_mixture p w
  let Γ (Z : Submodule (Values K)ᵐᵒᵖ X.Amb) := span (Values Ω)ᵐᵒᵖ (Φ '' Z)
  have gen A : Γ (span _ A) = span _ (Φ '' A) :=
    (span_le.2 (image_subset_iff.2 fun _ => map_mem_span Ψ Φ semi)).antisymm (Submodule.span_mono (image_mono subset_span))
  have fg D : (Γ (X.Γ D)).FG := let ⟨s, e⟩ := X.fg_Γ D; e ▸ gen s ▸ Submodule.fg_span (toFinite _)
  have low D : ∃ M, Rk (X.Γ D) ⊥ ≤ Rk (Γ (X.Γ D)) (beyond _ M) := by
    obtain ⟨t, sub⟩ : ∃ t, X.Γ D ≤ X.space (B t) := by
      obtain ⟨_ | t, z, s⟩ := X.exists_pad_subset fun G => D G + 1 * X.H G
      · cases z
      exact ⟨t, (X.Γ_le_space one_pos fun _ => le_rfl).trans
        (Rk.closure_mono (Ambient.lim_mono fun _ => Submodule.span_mono (image_mono (image_mono (by simpa [B] using s _)))))⟩
    have l := X.axioms.le_Rk_image (D := B t) (fun k : Fin (m t) => bdd t k) (φ := fun ξ k => Φ ξ (t.pair k)) (by simp [Φ, hφ]) (lim t) <| by
      filter_upwards [(lim t).eventually_le_const (lt_add_one _), tendsto_fst_pairFilter.eventually (Nat.hyperfilter_le_atTop (eventually_gt_atTop t))] with q a b
      exact big q t (Finset.mem_filter.2 ⟨Finset.mem_range.2 b, a⟩)
    refine ⟨t.pair (m t), (ENNReal.add_le_add_iff_left (Rk_ne_top (X.axioms.fg_space (B t)) (X.Γ D))).1 ?_⟩
    rw [Rk.add_of_le sub bot_le, Pads.Rk_space (stable t)]
    refine le_trans ?_ ((Rk.triangle (Γ (X.space (B t))) ..).trans (add_le_add ((Rk_image_le (Y := X.Γ D) (Y' := Γ (X.Γ D)) Ψ Φ semi _ fun ξ m => subset_span (mem_image_of_mem Φ m)).trans (by simp)) le_rfl))
    refine l.trans (le_trans (by rw [Submodule.map_span, image_image]; rfl)
      ((Rk.map_bot (LinearMap.funLeft _ _ fun k : Fin (m t) => t.pair k) _).trans_le (Rk.anti_right fun x i => ?_)))
    exact funext fun k => mem_beyond.1 i _ (Nat.pair_lt_pair_right t k.2)
  have rank D : Rk (Γ (X.Γ D)) ⊥ = Rk (X.Γ D) ⊥ :=
    ((Rk_image_le (Y := ⊥) Ψ Φ semi _ (by simp)).trans (by simp)).antisymm ((low D).choose_spec.trans (Rk.anti_right bot_le))
  have sat : Saturated (⊥ : Submodule (Values Ω)ᵐᵒᵖ (ℕ → Values Ω)) := LinearMap.iInf_ker_proj (R := (Values Ω)ᵐᵒᵖ) (φ := fun _ : ℕ => Values Ω) ▸
    .iInf fun _ => .comap saturated_bot _
  obtain ⟨S, c, l⟩ := exists_lies (e, (fun q t k => e q * a q t k), fun i => cut K X.F (X.κ i))
  obtain ⟨S', c', l'⟩ := exists_lies_all ((countable_iUnion fun i => (X.finite_base i).countable).image ev)
  obtain ⟨le, la, lc⟩ := by simpa only [lies_prod] using l.mono (subset_union_left (t := S'))
  obtain ⟨Y, cnt, sub, onOdd, gens⟩ := exists_sites_generators (c.union c') fg fun D g fix x m => by
    have F {R : Type} [OpField R] {s : R} (l : Lies (S ∪ S') s) : g • od s = od s := (lies_move odd l).fixed fix
    refine span_le.2 ?_ (map_mem_span (MulSemiringAction.toRingHom 𝔖 (Values Ω) g) (DistribSMul.toAddMonoidHom _ g) (fun _ _ => by ext; simp) m)
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Ambient.mk_surjective K _ _ ξ
    refine subset_span ⟨_, Pads.copy_mem_Γ (g := regroup⁻¹ * g * regroup) (fun i => ?_) (fun i s m => ?_) m, funext fun k => ?_⟩
    · simpa only [mul_smul, inv_smul_eq_iff, regroup_smul] using F (lc.apply i)
    · simpa only [mul_smul, inv_smul_eq_iff, regroup_smul] using F ((l' _ ⟨s, mem_iUnion.2 ⟨i, m⟩, rfl⟩).mono subset_union_right)
    · simp [-map_mul, -Pi.mul_apply, Φ, hφ, eval_apply, Finset.smul_sum, map_mul (p _), mul_smul, regroup_smul, F ((((la.apply _).apply _).apply _).apply _),
        fun l i => map_oddEmbedding (p l) _ ▸ F ((p l).lies_iff.2 (lc.apply i))]
  have lie q l : Lies Y (od (e q l)) := (lies_move odd ((le.apply q).apply l)).mono sub
  refine ⟨Values Ω, _, ρ, Y, hρ.isAmbient h cnt onOdd lie, fun _ => hρ.exists_pivot, fun V _ => hρ.interpolates h lie total light
    ((tendsto_const_div_atTop_nhds_zero_nat 2).comp (X.κ_top.comp tendsto_snd_pairFilter)) V, (Γ <| X.Γ ·), gens, fun {D D' s ξ} i m => ?_,
    fun D => (rank D).trans (X.Rk_Γ D), fun D => ?_, fun {D} p φ => ?_⟩
  · obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    refine (span_le (p := (Γ _).comap (DistribSMul.toLinearMap _ _ (ρ (.mk late s))))).2 ?_ m
    rintro _ ⟨ξ, m, rfl⟩
    refine subset_span ⟨_, i _ ξ m, funext fun k => ?_⟩
    obtain ⟨z, rfl⟩ := Ambient.mk_surjective K _ _ ξ
    change φ k _ = ρ _ * φ k _
    rw [X.mk_smul, hφ, hφ, hρ, ← map_mul]; congr 1; ext q
    simp only [Pi.mul_apply, eval_apply, IsWeights.mix_apply, map_mul, mul_assoc, (w q).mix_mul]
    simp [regroup_smul, fun a b : Ω => (commute_evenEmbedding_oddEmbedding a b).left_comm]
  · refine (low D).imp fun M l ξ m z => sat (X := Γ (X.Γ D) ⊓ beyond _ M) ?_ ⟨m, mem_beyond.2 z⟩
    rw [← rank, ← inf_bot_eq (beyond _ M), Rk.inf_right] at l
    exact le_zero_iff.1 ((ENNReal.add_le_add_iff_left (Rk_ne_top (fg D) _)).1 (l.trans (add_zero _).ge))
  obtain ⟨i, s⟩ := X.Γ_exact p φ
  have sup : Γ (X.Γ fun G => D G + max (G φ) 0) ⊔ Γ (X.Γ fun G => D G + max (-G φ) 0) = Γ (X.Γ fun G => D G + |G φ|) := by
    rw [← s, ← Submodule.span_union, ← image_union, ← gen, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  have mono : Monotone Γ := fun _ _ l => Submodule.span_mono (image_mono l)
  refine ⟨(Gauge.Closed.eq_of_le (G := Rk) (by simpa using sat.sup_of_field (fg D)) (i ▸ mono.map_inf_le ..) bot_le ?_ (Rk_ne_top (fg D) _)).symm, sup⟩
  rw [← ENNReal.add_le_add_iff_left (Rk_ne_top (fg fun G => D G + |G φ|) ⊥)]
  nth_rw 1 [← sup, Rk.sup_add_inf bot_le]
  simp only [rank]; rw [← Rk.sup_add_inf bot_le, i, s]

end Grand.Variety
