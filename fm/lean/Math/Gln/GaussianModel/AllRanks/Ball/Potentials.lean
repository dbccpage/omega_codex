import Gln.GaussianModel.AllRanks.Ball.Addition

noncomputable section
namespace Grand.Ball
open Filter Topology Set
open Space (A L)

variable {X : Type*} [Space X] {f g h : C(X, ℝ)} {σ τ : Meas X} {C : ℝ}

structure IsLocal (D : Submodule ℝ C(X, ℝ)) (Δ : C(X, ℝ) →ₗ[ℝ] Meas X) : Prop where
  dense : Dense (D : Set C(X, ℝ))
  one_mem : 1 ∈ D
  Δ_one : Δ 1 = 0
  sup_mem {h : C(X, ℝ)} : h ∈ D → h ⊔ 0 ∈ D
  symm {g h : C(X, ℝ)} : g ∈ D → h ∈ D → Δ g h = Δ h g
  nonneg {h : C(X, ℝ)} : h ∈ D → 0 ≤ Δ h h
  orth {h : C(X, ℝ)} : h ∈ D → Δ (h ⊔ 0) (-h ⊔ 0) = 0

namespace IsLocal
variable {D : Submodule ℝ C(X, ℝ)} {Δ : C(X, ℝ) →ₗ[ℝ] Meas X} (k : IsLocal D Δ)
include k

theorem disjoint (a : g ∈ D) (b : h ∈ D) (z : ∀ x, g x = 0 ∨ h x = 0) : Δ g h = 0 := by
  have key {g h} (a : g ∈ D) (b : h ∈ D) (z : ∀ x, g x = 0 ∨ h x = 0) : Δ (g ⊔ 0) (h ⊔ 0) = 0 := by
    refine Eq.trans (congrArg₂ (Δ · ·) ?_ ?_) (k.orth (D.sub_mem (k.sup_mem a) (k.sup_mem b))) <;> ext x <;> rcases z x with e | e <;> simp [e]
  have e (g : C(X, ℝ)) : g = g ⊔ 0 - -g ⊔ 0 := by ext; simp
  rw [e g, e h]
  simp [key a b z, key (D.neg_mem a) b (by simpa), key a (D.neg_mem b) (by simpa), key (D.neg_mem a) (D.neg_mem b) (by simpa)]

theorem kato_inequality (d : h ∈ D) : ‖Δ (h ⊔ 0)‖ ≤ 2 * ‖Δ h‖ := by
  have d' := k.sup_mem d
  have key {f M} (a : f ∈ D) (l : ∀ x, f x ∈ Icc 0 M) : Δ (h ⊔ 0) f ≤ ‖Δ h‖ * M := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨Λ, pos, big⟩ := exists_pos_lt_mul e (Δ f f)
    have dq := D.sub_mem a (D.smul_mem Λ d')
    obtain ⟨p, dp, v⟩ : ∃ p ∈ D, ∀ x, p x = max (f x - Λ * max (h x) 0) 0 := ⟨_, k.sup_mem dq, fun _ => rfl⟩
    have e₁ := k.disjoint (D.sub_mem d d') (D.sub_mem a dp) fun x => by rcases le_total 0 (h x) with c | c <;> simp [v, c, (l x).1]
    have e₂ := k.disjoint (D.sub_mem dq dp) dp fun x => by rcases max_choice (f x - Λ * max (h x) 0) 0 with c | c <;> simp [(v x).trans c]
    have e₃ := k.nonneg (D.sub_mem a (D.smul_mem 2 dp))
    have e₄ := (abs_le.1 (abs_apply_le (Δ h) (h := f - p) (t := M) (norm_le fun x => by
      have := mul_nonneg pos.le (le_max_right (h x) 0); have := (l x).1; have := (l x).2
      simp only [ContinuousMap.sub_apply, v, abs_le]; rcases max_cases (f x - Λ * max (h x) 0) 0 with ⟨c, _⟩ | ⟨c, _⟩ <;> constructor <;> linarith))).2
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, k.symm dp a] at e₁ e₂ e₃ e₄
    have : Δ (h ⊔ 0) p ≤ ε := le_of_mul_le_mul_left (by linarith [k.nonneg a]) pos
    linarith
  have this (f) : Δ (h ⊔ 0) f ≤ 2 * ‖Δ h‖ * ‖f‖ := k.dense.induction (P := fun f => Δ (h ⊔ 0) f ≤ 2 * ‖Δ h‖ * ‖f‖) (fun f a => by
    have := key (M := 2 * ‖f‖) (D.add_mem a (D.smul_mem ‖f‖ k.one_mem)) fun x => by
      have := abs_le.1 (abs_le_norm f x); simp; constructor <;> linarith [this.1, this.2]
    simp [k.symm d' k.one_mem, k.Δ_one] at this; linarith) (isClosed_le (by fun_prop) (by fun_prop)) f
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => abs_le'.2 ⟨this f, by simpa using this (-f)⟩

end IsLocal

def IsPot (g : C(X, ℝ)) (σ : Meas X) : Prop := ∀ h ∈ (L (X := X)).D, L.Δ h g = σ h

theorem IsPot.unique (a : IsPot g σ) (b : IsPot g τ) : σ = τ :=
  DFunLike.ext' (σ.continuous.ext_on L.dense τ.continuous fun h d => (a h d).symm.trans (b h d))

theorem IsPot.add (a : IsPot f σ) (b : IsPot g τ) : IsPot (f + g) (σ + τ) := fun h d => by simp [a h d, b h d]
theorem IsPot.smul (c : ℝ) (a : IsPot f σ) : IsPot (c • f) (c • σ) := fun h d => by simp [a h d]

variable (X) in
def D : Submodule ℝ C(X, ℝ) where
  carrier := {g | ∃ σ, IsPot g σ}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, a.smul c⟩

variable (X) in
theorem exists_Δ : ∃ Δ : C(X, ℝ) →ₗ[ℝ] Meas X, ∀ g ∈ D X, IsPot g (Δ g) := by
  choose s e using fun g : D X => show ∃ σ, IsPot g.1 σ from g.2
  obtain ⟨Δ, k⟩ := LinearMap.exists_extend (K := ℝ) (p := D X) (V' := Meas X)
    ⟨⟨s, fun a b => (e _).unique ((e a).add (e b))⟩, fun c a => (e _).unique ((e a).smul c)⟩
  exact ⟨Δ, fun g d => (show s ⟨g, d⟩ = Δ g from (LinearMap.congr_fun k ⟨g, d⟩).symm) ▸ e ⟨g, d⟩⟩

def Δ : C(X, ℝ) →ₗ[ℝ] Meas X := (exists_Δ X).choose

theorem isPot (d : g ∈ D X) : IsPot g (Δ g) := (exists_Δ X).choose_spec g d
theorem IsPot.mem (a : IsPot g σ) : g ∈ D X := ⟨σ, a⟩
theorem IsPot.eq (a : IsPot g σ) : Δ g = σ := (isPot a.mem).unique a
theorem isPot_laplacian_of_mem_domain (d : g ∈ L.D) : IsPot g (L.Δ g) := fun _ e => L.symm e d
theorem dense_D : Dense (D X : Set C(X, ℝ)) := L.dense.mono fun _ d => (isPot_laplacian_of_mem_domain d).mem
theorem one_mem_D : 1 ∈ D X := (isPot_laplacian_of_mem_domain L.one_mem).mem
theorem const_mem (c : ℝ) : c • 1 ∈ D X := (D X).smul_mem c one_mem_D
@[simp] theorem Δ_one : Δ (1 : C(X, ℝ)) = 0 := (isPot_laplacian_of_mem_domain L.one_mem).eq.trans L.Δ_one

@[elab_as_elim] theorem D_induction {p : C(X, ℝ) → Prop} (h : C(X, ℝ)) (c : IsClosed {h | p h}) (k : ∀ h ∈ D X, p h) : p h := dense_D.induction k c h

def Deg (g : C(X, ℝ)) (C : ℝ) : Prop := g ∈ D X ∧ ‖Δ g‖ ≤ C

theorem exists_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Submodule ℝ E) (F : E →ₗ[ℝ] ℝ) (c : 0 ≤ C)
    (l : ∀ h ∈ p, |F h| ≤ C * ‖h‖) : ∃ σ : E →L[ℝ] ℝ, (∀ h ∈ p, F h = σ h) ∧ ‖σ‖ ≤ C := by
  have b (h) : ‖F.domRestrict p h‖ ≤ C * ‖h‖ := l h h.2
  obtain ⟨σ, e, n⟩ := exists_extension_norm_eq p ((F.domRestrict p).mkContinuous C b)
  exact ⟨σ, fun h d => (e ⟨h, d⟩).symm, n.trans_le (LinearMap.mkContinuous_norm_le _ c b)⟩

theorem deg_of_bound (c : 0 ≤ C) (l : ∀ h ∈ (L (X := X)).D, |L.Δ h g| ≤ C * ‖h‖) : Deg g C := by
  obtain ⟨σ, p : IsPot g σ, n⟩ := exists_extension (L (X := X)).D ⟨⟨fun h => L.Δ h g, by simp⟩, by simp⟩ c l
  exact ⟨p.mem, by rw [p.eq]; exact n⟩

theorem Deg.bound (d : Deg g C) (h) : |Δ g h| ≤ C * ‖h‖ := (Δ g).le_of_opNorm_le d.2 h

theorem Deg.limit {ι} {l : Filter ι} [l.NeBot] {G : ι → C(X, ℝ)} (d : ∀ i, Deg (G i) C) (t : Tendsto G l (𝓝 g)) : Deg g C :=
  deg_of_bound ((norm_nonneg _).trans (d l.nonempty_of_neBot.some).2) fun h e =>
    le_of_tendsto' (((L.Δ h).continuous.tendsto _).comp t).abs fun i => by simpa [isPot (d i).1 h e] using (d i).bound h

theorem tendsto_Δ {ι} {l : Filter ι} [l.NeBot] {G F : ι → C(X, ℝ)} (d : ∀ i, Deg (G i) C) (t : Tendsto G l (𝓝 g)) (s : Tendsto F l (𝓝 f)) :
    Tendsto (fun i => Δ (G i) (F i)) l (𝓝 (Δ g f)) := Metric.tendsto_nhds.2 fun ε e => by
  have dg := Deg.limit d t
  have c := (norm_nonneg _).trans dg.2
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (2 * C + 1)
  obtain ⟨h, dh, near⟩ := L.dense.exists_dist_lt f p
  filter_upwards [(s.dist tendsto_const_nhds).eventually_lt_const near, Metric.tendsto_nhds.1 (((L.Δ h).continuous.tendsto _).comp t) δ p] with i a b
  have u := ((d i).bound (F i - h)).trans (mul_le_mul_of_nonneg_left (dist_eq_norm (F i) h ▸ a.le) c)
  have v := (dg.bound (f - h)).trans (mul_le_mul_of_nonneg_left (dist_eq_norm f h ▸ near.le) c)
  simp only [Function.comp, isPot (d i).1 h dh, isPot dg.1 h dh, Real.dist_eq, map_sub, abs_le, abs_lt] at b u v ⊢
  constructor <;> linarith [b.1, b.2, u.1, u.2, v.1, v.2]

theorem conv_laplacian_eq_dil_conv (a : g ∈ L.D) (b : h ∈ D X) : conv (L.Δ g) h = dil (-1) (conv (Δ h) g) := ext_pt fun c => by
  rw [dil_apply, neg_one_smul', ← pt_neg, conv_pt, conv_pt, ← isPot b _ (show pull _ g ∈ _ from L.shift_mem (-c) a), Δ_pull a, neg_neg]

theorem isPot_conv (σ) (d : h ∈ D X) : IsPot (conv σ h) (Δ h ⊚ rev σ) := fun g a => by rw [conv_swap, conv_laplacian_eq_dil_conv a d, mul_swap]; rfl
theorem conv_mem (σ) (d : h ∈ D X) : conv σ h ∈ D X := (isPot_conv σ d).mem
theorem Δ_conv (σ) (d : h ∈ D X) : Δ (conv σ h) = Δ h ⊚ rev σ := (isPot_conv σ d).eq
theorem T_mem (x) (d : h ∈ D X) : T x h ∈ D X := by simpa using conv_mem (dirac x) d
theorem Δ_T (x) (d : h ∈ D X) (g) : Δ (T x h) g = Δ h (T (-x) g) := by simpa using congr($(Δ_conv (dirac x) d) g)

theorem isPot_dil (k) (d : h ∈ D X) : IsPot (dil k h) (push k⁻¹ (Δ h)) := fun g a => by
  have b : dil k⁻¹ g ∈ L.D := L.scale_mem _ a
  have : L.Δ (dil k (dil k⁻¹ g)) (dil k h) = _ := L.Δ_scale k h b
  simpa [dil_dil, isPot d _ b] using this

theorem dil_mem (k) (d : h ∈ D X) : dil k h ∈ D X := (isPot_dil k d).mem
theorem Δ_dil (k) (d : h ∈ D X) : Δ (dil k h) = push k⁻¹ (Δ h) := (isPot_dil k d).eq

theorem exists_seq_bounded_laplacian_tendsto (d : g ∈ D X) : ∃ C, ∃ G : ℕ → C(X, ℝ), (∀ i, G i ∈ L.D ∧ ‖L.Δ (G i)‖ ≤ C) ∧ Tendsto G atTop (𝓝 g) := by
  obtain ⟨C, u⟩ := (L (X := X)).unit
  let σ := rev (Δ g)
  let B := {h : C(X, ℝ) | h ∈ L.D ∧ ‖L.Δ h‖ ≤ ‖σ‖ * C}
  have cv : Convex ℝ B := by
    convert (L (X := X)).D.convex.inter ((convex_closedBall (0 : Meas X) (‖σ‖ * C)).linear_preimage L.Δ) using 1; ext; simp [B]
  refine ⟨‖σ‖ * C, mem_closure_iff_seq_limit (s := B).1 (isClosed_closure.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_))⟩
  obtain ⟨p, dp, b, u⟩ := u {g} _ (half_pos e)
  refine ⟨conv (L.Δ p) g + g far • 1, ?_, (dist_eq_norm' ..).trans_lt ((norm_le_of_pt fun a => ?_).trans_lt (half_lt_self e))⟩
  · have dq : dil (-1) p ∈ L.D := L.scale_mem _ dp
    have bq : ‖L.Δ (dil (-1) p)‖ ≤ C := by rw [← (isPot_laplacian_of_mem_domain dq).eq, Δ_dil _ (isPot_laplacian_of_mem_domain dp).mem, (isPot_laplacian_of_mem_domain dp).eq]; exact (norm_push_le ..).trans b
    rw [show conv (L.Δ p) g = conv σ (dil (-1) p) by simp [conv_laplacian_eq_dil_conv dp d, conv_dil, σ]]
    generalize dil (-1) p = q at dq bq
    by_contra n
    obtain ⟨Λ, t, lo, hi⟩ := geometric_hahn_banach_closed_point cv.closure isClosed_closure n
    have key (c : ℝ) (e : |c| = ‖σ‖) (a) : c * conv Λ q (pt a) ≤ t - g far * Λ 1 := by
      have := lo (c • pull (L.shift a) q + g far • 1) (subset_closure ⟨L.D.add_mem (L.D.smul_mem _ (L.shift_mem a dq)) (L.D.smul_mem _ L.one_mem), by
        simpa [L.Δ_one, norm_smul, e] using mul_le_mul_of_nonneg_left ((norm_Δ_pull dq a).trans bq) (norm_nonneg σ)⟩)
      simp [conv_pt] at this ⊢; linarith
    have : ‖‖σ‖ • conv Λ q‖ ≤ _ := norm_le_of_pt fun a => abs_le'.2 ⟨key _ (abs_norm _) a, by simpa using key (-‖σ‖) (by simp) a⟩
    simp only [norm_smul, norm_norm, map_add, map_smul, smul_eq_mul, conv_swap Λ] at this hi
    linarith [(abs_le.1 (abs_apply_le σ (le_refl ‖conv Λ q‖))).2]
  · refine le_of_eq_of_le (congrArg _ ?_) (u g (by simp) a)
    show conv _ g (pt a) + g far * 1 - g (pt a) = L.Δ p (pull _ g) - (g (pt a) - g far)
    rw [conv_pt]; ring

theorem isLocal : IsLocal (D X) Δ := by
  have old : IsLocal (L (X := X)).D L.Δ := ⟨L.dense, L.one_mem, L.Δ_one, L.sup_mem, L.symm, L.nonneg, L.orth⟩
  have deg {g : C(X, ℝ)} {C} (a : g ∈ L.D ∧ ‖L.Δ g‖ ≤ C) : Deg g C := ⟨(isPot_laplacian_of_mem_domain a.1).mem, (isPot_laplacian_of_mem_domain a.1).eq ▸ a.2⟩
  have pos {g : C(X, ℝ)} {C} (a : g ∈ L.D ∧ ‖L.Δ g‖ ≤ C) : Deg (g ⊔ 0) (2 * C) := deg ⟨L.sup_mem a.1, (old.kato_inequality a.1).trans (by linarith [a.2])⟩
  have c : Continuous fun g : C(X, ℝ) => g ⊔ 0 := ContinuousMap.continuous_postcomp ⟨fun t : ℝ => max t 0, by fun_prop⟩
  refine ⟨dense_D, one_mem_D, Δ_one, fun d => ?_, fun {g h} d e => ?_, fun d => ?_, fun d => ?_⟩ <;> obtain ⟨C, G, m, t⟩ := exists_seq_bounded_laplacian_tendsto d
  · exact (Deg.limit (fun i => pos (m i)) ((c.tendsto _).comp t)).1
  · exact tendsto_nhds_unique (tendsto_Δ (fun i => deg (m i)) t tendsto_const_nhds)
      ((((Δ h).continuous.tendsto _).comp t).congr fun i => by rw [(isPot_laplacian_of_mem_domain (m i).1).eq, isPot e _ (m i).1]; rfl)
  · exact ge_of_tendsto' (tendsto_Δ (fun i => deg (m i)) t t) fun i => (isPot_laplacian_of_mem_domain (m i).1).eq ▸ L.nonneg (m i).1
  · exact tendsto_nhds_unique (tendsto_Δ (fun i => pos (m i)) ((c.tendsto _).comp t) ((c.tendsto _).comp t.neg))
      (tendsto_const_nhds.congr fun i => by rw [(isPot_laplacian_of_mem_domain (L.sup_mem (m i).1)).eq]; exact (L.orth (m i).1).symm)

theorem Δ_symm (a : g ∈ D X) (b : h ∈ D X) : Δ g h = Δ h g := isLocal.symm a b
theorem Δ_nonneg (d : h ∈ D X) : 0 ≤ Δ h h := isLocal.nonneg d

theorem sup_mem (a : g ∈ D X) (b : h ∈ D X) : g ⊔ h ∈ D X := by
  convert add_mem (isLocal.sup_mem (sub_mem a b)) b using 1; ext; simp [← max_add_add_right]

theorem inf_mem (a : g ∈ D X) (b : h ∈ D X) : g ⊓ h ∈ D X := by
  convert neg_mem (sup_mem (neg_mem a) (neg_mem b)) using 1; ext; simp [max_neg_neg]

variable (X) in
theorem exists_unit : ∃ C, ∀ (g h : C(X, ℝ)), ∀ ε > 0, ∃ p ∈ D X, ‖Δ p‖ ≤ C ∧ ‖conv (Δ p) g - (g - g far • 1)‖ ≤ ε ∧ ‖conv (Δ p) h - (h - h far • 1)‖ ≤ ε := by
  classical
  obtain ⟨C, u⟩ := (L (X := X)).unit
  refine ⟨C, fun g h ε e => ?_⟩
  obtain ⟨p, d, b, u⟩ := u {g, h} ε e
  have (f) (m : f ∈ ({g, h} : Finset _)) : ‖conv (L.Δ p) f - (f - f far • 1)‖ ≤ ε := norm_le_of_pt fun a => by
    show |conv _ f (pt a) - (f (pt a) - f far * 1)| ≤ ε
    rw [conv_pt, mul_one]; exact u f m a
  refine ⟨p, (isPot_laplacian_of_mem_domain d).mem, ?_⟩
  rw [(isPot_laplacian_of_mem_domain d).eq]; exact ⟨b, this g (by simp), this h (by simp)⟩

end Grand.Ball
