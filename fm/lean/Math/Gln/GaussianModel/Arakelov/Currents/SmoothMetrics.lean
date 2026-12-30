import Gln.GaussianModel.Arakelov.HermitianLineBundles.DivisionBySections
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real Topology Analysis ComplexConjugate
variable {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {D E : MetrisedLineBundle σ ι} {s t : ℚ}

variable (Y) in
def ball (t : ℚ) : Set (MetrisedLineBundle σ ι) := {D | Y.Positive (t • .unit + D) ∧ Y.Positive (t • .unit - D)}

theorem ball_mono (h : D ∈ Y.ball s) (l : s ≤ t) : D ∈ Y.ball t :=
  have k := Positive.unit.smul (sub_nonneg.2 l); ⟨(h.1.add k).cast, (h.2.add k).cast⟩

theorem ball_add (h : D ∈ Y.ball s) (k : E ∈ Y.ball t) : D + E ∈ Y.ball (s + t) := ⟨(h.1.add k.1).cast, (h.2.add k.2).cast⟩

theorem ball_neg (h : D ∈ Y.ball s) : -D ∈ Y.ball s := ⟨h.2.cast, h.1.cast⟩

theorem ball_smul (h : D ∈ Y.ball s) (l : 0 ≤ t) : t • D ∈ Y.ball (t * s) := ⟨(h.1.smul l).cast, (h.2.smul l).cast⟩

theorem ball_nsmul (h : D ∈ Y.ball s) (n : ℕ) : n • D ∈ Y.ball (n * s) := Nat.cast_smul_eq_nsmul ℚ n D ▸ ball_smul h n.cast_nonneg

theorem const_mem_ball (c) : .const c ∈ Y.ball 0 := ⟨(Positive.const c).cast, (Positive.const (-c)).cast⟩

theorem unit_mem_ball : .unit ∈ Y.ball 1 := ⟨(Positive.unit.add .unit).cast, (Positive.const 0).cast⟩

variable (Y) in
def bounded : Submodule ℚ (MetrisedLineBundle σ ι) where
  carrier := {D | ∃ t, D ∈ Y.ball t}
  zero_mem' := ⟨0, const_mem_ball 0⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, ball_add h k⟩
  smul_mem' := fun t D ⟨_, h⟩ => (le_total 0 t).elim (⟨_, ball_smul h ·⟩) fun l => ⟨_, neg_smul_neg t D ▸ ball_smul (ball_neg h) (neg_nonneg.2 l)⟩

theorem eventually_ball (h : D ∈ Y.bounded) : ∀ᶠ n : ℕ in atTop, D ∈ Y.ball n :=
  h.elim fun t h => (tendsto_natCast_atTop_atTop.eventually_ge_atTop t).mono fun _ => ball_mono h

theorem eventually_narrow (h : D ∈ Y.bounded) (p : 0 < t) : ∀ᶠ n : ℕ in atTop, (n : ℚ)⁻¹ • D ∈ Y.ball t := h.elim fun s h =>
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop (s / t)).mono fun n l =>
    ball_mono (ball_smul h (by positivity)) (inv_mul_le_of_le_mul₀ n.cast_nonneg p.le ((div_le_iff₀ p).1 l))

theorem Positive.congr (h : Y.Positive D) (e : D.1 = E.1) (k : ∀ v : Y.sphere, D.2 v = E.2 v) : Y.Positive E := ⟨e ▸ h.nonneg, fun ε p =>
  let ⟨m, a, _, f, _, h⟩ := h.base ε p; ⟨m, a, _, f, _, (h.near (E := m • E) (e' := 0) (by simp [e]) fun v => by simp [k v]).mono (by simp)⟩⟩

def Same (v w : Y.sphere) : Prop := ∃ t : ι → ℂ, (∀ i, ‖t i‖ = 1) ∧ w.1 = t ∘ Y.block * v

variable {v w x : Y.sphere}

theorem Same.norm_ev (h : Same v w) {a f} (m : f ∈ Y.deg a) : ‖Y.ev w f‖ = ‖Y.ev v f‖ := by
  obtain rfl | n := eq_or_ne f 0
  · simp
  obtain ⟨n, rfl⟩ := exists_nat m n
  obtain ⟨p, m, rfl⟩ := m
  obtain ⟨t, one, e⟩ := h
  simp [e, eval_mul m, one]

theorem Same.eq (h : Same v w) (m : D ∈ Y.bounded) : D.2 w = D.2 v := by
  obtain ⟨t, m, -⟩ := m
  suffices ∀ v w, (∀ a, ∀ f ∈ Y.deg a, ‖Y.ev w f‖ = ‖Y.ev v f‖) → D.2 w ≤ D.2 v from (this v w fun _ _ => h.norm_ev).antisymm (this w v fun _ _ m => (h.norm_ev m).symm)
  refine fun v w h => le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨m, a, _, _, s, b⟩ := m.base ε p
  obtain ⟨k, l⟩ := b.large w
  have := exp_le_exp.1 (l.trans ((h _ _ (b.sec k).mem).trans_le ((b.sec k).le v)))
  exact le_of_mul_le_mul_left (by simp at this; linarith) (Nat.cast_pos.2 a)

theorem continuous_bounded (m : D ∈ Y.bounded) : Continuous fun v : Y.sphere => D.2 v := m.elim fun _ h => by simpa using h.1.continuous

theorem Covers.saturate {κ : Type} {E : κ → _} {V} (h : Y.Covers E V) (m : ∀ k, E k ∈ Y.bounded) : Y.Covers E {v | ∃ w ∈ V, Same v w} := fun ε p =>
  let ⟨n, a, u, b, h⟩ := h ε p; ⟨n, a, u, b, fun _ ⟨w, i, s⟩ => by simpa only [s.eq (m _), s.norm_ev (b _).mem] using h w i⟩

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {Z : (σ → ℂ) → F} {f g : (σ → ℂ) → ℝ}

variable (Y) in
structure Smooth (Z : (σ → ℂ) → F) : Prop where
  same {v w : Y.sphere} : Same v w → Z w = Z v
  diff (v : Y.sphere) : ContDiffAt ℝ 2 Z v

namespace Smooth

theorem comp (h : Y.Smooth Z) {ψ : F → G} (d : ∀ v : Y.sphere, ContDiffAt ℝ 2 ψ (Z v)) : Y.Smooth fun v => ψ (Z v) :=
  ⟨fun s => congrArg ψ (h.same s), fun v => (d v).comp _ (h.diff v)⟩

theorem pi {κ : Type} [Fintype κ] {Z : κ → (σ → ℂ) → F} (h : ∀ k, Y.Smooth (Z k)) : Y.Smooth fun v k => Z k v :=
  ⟨fun s => funext fun k => (h k).same s, fun v => contDiffAt_pi.2 fun k => (h k).diff v⟩

theorem tame (h : Y.Smooth Z) : ∃ C > 0, Tame Y.sphere C C Z := ((eventually_gt_atTop 0).and (eventually_tame Y.isCompact_sphere fun v m => h.diff ⟨v, m⟩)).exists

theorem invariant (h : Y.Smooth f) : Y.Invariant f := fun v m t one => h.same (v := ⟨v, m⟩) (w := ⟨_, turn_mem m one⟩) ⟨t, one, rfl⟩

end Smooth

theorem tame_mem_ball (inv : Y.Invariant f) (h : Tame Y.sphere 1 1 f) : (0, f) ∈ Y.ball 3 :=
  ⟨(positive_of_tame inv h).cast, (positive_of_tame (f := -f) (by simpa [Invariant] using inv) (by simpa using h.smul (-1))).cast⟩

theorem norm_linear_le (x v : Y.sphere) (i) : ‖Y.ev v (Y.linear (star x.1) i)‖ ≤ 1 := by
  rw [ev_linear]
  refine (norm_sum_le_of_le _ (n := fun s => (‖x.1 s‖ ^ 2 + ‖v.1 s‖ ^ 2) / 2) fun s _ => by simp; linarith [two_mul_le_add_sq ‖x.1 s‖ ‖v.1 s‖]).trans ?_
  rw [← sum_div, sum_add_distrib, ← square, ← square, x.2.2, v.2.2]; simp

theorem ev_linear_self (x : Y.sphere) (i) : Y.ev x (Y.linear (star x.1) i) = 1 := by
  simp only [ev_linear, Pi.star_apply, Complex.star_def, Complex.conj_mul']; exact_mod_cast x.2.2 i

theorem positive_degree {a : ι → ℚ} (h : 0 ≤ a) : Y.Positive (a, 0) := by
  have this i : Y.Positive (Pi.single i 1, 0) := positive_of_peaks (by simp) continuous_const fun x =>
    ⟨_, ⟨linear_mem (star x.1) i, fun v => by simpa using norm_linear_le x v i⟩, by simp [ev_linear_self]⟩
  exact Positive.cast (Y.cone.sum_mem (t := univ) fun i _ => (this i).smul (h i)) (by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])

theorem degree_mem_ball {a : ι → ℚ} (h : ∀ i, |a i| ≤ t) : (a, 0) ∈ Y.ball t :=
  ⟨(positive_degree (a := (t + a ·)) fun i => by simp; linarith [abs_le.1 (h i)]).cast, (positive_degree (a := (t - a ·)) fun i => by simp; linarith [abs_le.1 (h i)]).cast⟩

theorem Smooth.exists_ball (h : Y.Smooth f) : ∃ t, ∀ c : ℝ, |c| ≤ 1 → (0, c • f) ∈ Y.ball t := by
  obtain ⟨C, p, k⟩ := h.tame
  obtain ⟨n, l⟩ := exists_nat_ge C
  have n0 := p.trans_le l
  refine ⟨n * 3, fun c one => ?_⟩
  have l : |c / n| * C ≤ 1 := by grw [abs_div, one, l]; simp [n0.ne']
  convert ball_nsmul (tame_mem_ball (Y := Y) (fun v m t o => by simp [h.invariant v m t o]) ((k.smul (c / n)).mono l l)) n using 1
  bundles

theorem Smooth.mem (h : Y.Smooth D.2) : D ∈ Y.bounded := h.exists_ball.elim fun _ h =>
  ⟨_, by simpa using ball_add (degree_mem_ball fun i => single_le_sum (f := (|D.1 ·|)) (by simp) (mem_univ i)) (h 1 (by simp))⟩

theorem smooth_normSq {a f} (m : f ∈ Y.forms a) : Y.Smooth fun v => ‖MvPolynomial.eval v f‖ ^ 2 :=
  ⟨fun s => by simpa using s.norm_ev ⟨f, m, rfl⟩, fun _ => .norm_sq ℂ ((AnalyticOnNhd.eval_mvPolynomial f).contDiff.restrict_scalars ℝ).contDiffAt⟩

theorem exists_bump {V} (m : V ∈ 𝓝 x) : ∃ β : _ → ℝ, Y.Smooth β ∧ (∀ v, β v ∈ Set.Icc 0 1) ∧ (∀ᶠ v in 𝓝 x, β v.1 = 0) ∧ ∀ v : Y.sphere, β v ≠ 1 → ∃ w ∈ V, Same v w := by
  obtain ⟨η, p, ball⟩ := Metric.mem_nhds_iff.1 m
  choose l hom e using Y.linear_mem (star x.1)
  have e (v : Y.sphere) i : MvPolynomial.eval v (l i) = Y.ev v (Y.linear (star x.1) i) := by simp [← e]
  have s := (Smooth.pi fun i => smooth_normSq (hom i)).comp (ψ := fun y => 4 / η ^ 2 * ∑ i, (1 - y i) - 1) fun _ => by fun_prop
  refine ⟨_, s.comp fun _ => smoothTransition.contDiffAt, fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    (((s.diff x).continuousAt.comp continuousAt_subtype_val).eventually_le_const (u := 0) (by simp [e, ev_linear_self])).mono fun _ => smoothTransition.zero_of_nonpos, fun v n => ?_⟩
  choose t one turn using fun i => Complex.exists_norm_eq_mul_self (Y.ev v (Y.linear (star x.1) i))
  let w : Y.sphere := ⟨_, turn_mem v.2 one⟩
  refine ⟨w, ball (show dist w.1 x.1 < η from (dist_pi_lt_iff p).2 fun s => lt_of_pow_lt_pow_left₀ 2 p.le ?_), t, one, rfl⟩
  have sq i : Y.square (w.1 - x.1) i = Y.square w i + Y.square x i - 2 * ‖Y.ev v (Y.linear (star x.1) i)‖ := by
    rw [← Complex.ofReal_re ‖_‖, turn, ev_linear]
    simp only [square, mul_sum, Complex.re_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s m => by simp [-norm_mul, -Complex.norm_mul, w, (mem_filter.1 m).2, Complex.sq_norm, Complex.normSq_apply]; ring
  have a := lt_of_not_ge (mt smoothTransition.one_of_one_le n)
  simp only [e] at a
  grw [← single_le_sum (fun i _ => by simpa using norm_linear_le x v i) (mem_univ (Y.block s))] at a
  grw [dist_eq_norm, ← Pi.sub_apply, Y.sq_le_square, sq, w.2.2, x.2.2]
  field_simp at a; nlinarith [norm_linear_le x v (Y.block s), norm_nonneg (Y.ev v (Y.linear (star x.1) (Y.block s)))]

variable [FiniteDimensional ℝ F]

variable (F) in
theorem exists_squeeze : ∃ (R : F → F) (C : ℝ), 0 < C ∧ ContDiff ℝ 2 R ∧ Tame .univ C C R ∧ (∀ z, ‖R z‖ ≤ 1) ∧ ∀ᶠ z in 𝓝 0, R z = z := by
  let b : ContDiffBump (0 : F) := ⟨2⁻¹, 1, by simp, by norm_num⟩
  have d : ContDiff ℝ 2 fun z => b z • z := b.contDiff.smul contDiff_id
  have c : HasCompactSupport fun z => b z • z := b.hasCompactSupport.smul_right
  obtain ⟨K, h⟩ := d.lipschitzWith_of_hasCompactSupport c (by simp)
  obtain ⟨K', k⟩ := (d.fderiv_right (m := 1) le_rfl).lipschitzWith_of_hasCompactSupport (c.fderiv ℝ) (by simp)
  have le x : ‖fderiv ℝ (fun z => b z • z) x‖ ≤ max 1 (max (K : ℝ) K') := by simp [norm_fderiv_le_of_lipschitz ℝ h]
  refine ⟨_, _, by simp, d, fun x i => ⟨_, le x, fun v j => tame_of_convex convex_univ (fun x _ => d.differentiable (by simp) x) (fun x _ => le x) (by simp)
    (fun x _ v _ => (k.norm_sub_le v x).trans (by gcongr; simp)) i j⟩, fun z => ?_, b.eventuallyEq_one.mono (by simp +contextual)⟩
  obtain l | l := le_total ‖z‖ 1
  · grw [norm_smul, l, norm_of_nonneg b.nonneg, b.le_one, mul_one]
  · simp [b.zero_of_le_dist (x := z) (by simpa)]

theorem Smooth.exists_germ (h : Y.Smooth Z) {ψ : F → G} (d : ContDiffAt ℝ 2 ψ (Z x)) : ∃ f, Y.Smooth f ∧ ∀ᶠ v : Y.sphere in 𝓝 x, f v = ψ (Z v) := by
  obtain ⟨R, -, -, c, -, le, id⟩ := exists_squeeze F
  obtain ⟨ρ, p, d⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (d.eventually (by simp))
  have := (h.diff x).continuousAt
  refine ⟨_, h.comp (ψ := fun z => ψ (Z x + ρ • R (ρ⁻¹ • (z - Z x)))) fun v => .comp (g := ψ) _ (d (by simp [norm_smul, abs_of_pos p, p, le])) (by fun_prop), ?_⟩
  filter_upwards [(show Tendsto (fun v : Y.sphere => ρ⁻¹ • (Z v - Z x)) (𝓝 x) (𝓝 0) by convert ContinuousAt.tendsto _; simp; fun_prop).eventually id] with v e
  simp [e, p.ne']

theorem Smooth.exists_narrow (h : Y.Smooth Z) (zero : Z x = 0) {ψ : F → ℝ} (d : ContDiffAt ℝ 2 ψ 0) (o : fderiv ℝ ψ =o[𝓝 0] id) :
    ∃ f, (0, f) ∈ Y.ball 3 ∧ ∀ᶠ v : Y.sphere in 𝓝 x, f v = ψ (Z v) := by
  obtain ⟨R, K, K0, -, tR, le, id⟩ := exists_squeeze F
  obtain ⟨C, C0, tZ⟩ := h.tame
  have one : fderiv ℝ ψ 0 = 0 := o.isBigO.eq_zero_imp.self_of_nhds rfl
  obtain ⟨ε, e0, small⟩ : ∃ ε > 0, ε * ((K * C) ^ 2 + K * C ^ 2 + K * C) = 1 := ⟨_, by positivity, inv_mul_cancel₀ (by positivity)⟩
  obtain ⟨ρ, p, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| (((d.fderiv_right (m := 1) le_rfl).hasStrictFDerivAt' (f' := 0)
    (.of_isLittleO (by simpa [one] using! o)) one_ne_zero).isLittleO.bound e0).and (continuousAt_fst.eventually (d.eventually (by simp)))
  wlog l : ρ ≤ 1 generalizing ρ
  · exact this 1 one_pos (fun _ m => k (Metric.closedBall_subset_closedBall (le_of_not_ge l) m)) le_rfl
  have k {y z : F} (i : y ∈ Metric.closedBall 0 ρ) (j : z ∈ Metric.closedBall 0 ρ) := @k (y, z) (closedBall_prod_same (0 : F) (0 : F) ρ ▸ ⟨i, j⟩)
  have b y (i : y ∈ Metric.closedBall 0 ρ) : ‖fderiv ℝ ψ y‖ ≤ ε * ρ := by
    grw [← mem_closedBall_zero_iff.1 i]; simpa [one] using (k i (Metric.mem_closedBall_self p.le)).1
  have t : Tame (Metric.closedBall 0 ρ) (ε * ρ) ε ψ := fun y i => ⟨_, b y i, fun z j =>
    tame_of_convex (convex_closedBall ..) (fun _ i => (k i i).2.differentiableAt (by simp)) b e0.le (fun _ i _ j => by simpa using (k j i).1) i j⟩
  have t := t.comp ((tR.smul ρ).comp (tZ.smul ρ⁻¹) (Set.mapsTo_univ ..) (by positivity)) (fun _ _ => by simp [norm_smul, abs_of_pos p, p, le]) e0.le
  rw [abs_inv, abs_of_pos p] at t
  refine ⟨_, tame_mem_ball (fun v m t one => ?_) (t.mono ?_ ?_), ?_⟩
  · simp [show Z (t ∘ Y.block * v) = Z v from h.same (v := ⟨v, m⟩) (w := ⟨_, turn_mem m one⟩) ⟨t, one, rfl⟩]
  · rw [← small]; field_simp; nlinarith
  · rw [← small]; field_simp; nlinarith
  have := (h.diff x).continuousAt
  filter_upwards [(show Tendsto (fun v : Y.sphere => ρ⁻¹ • Z v) (𝓝 x) (𝓝 0) by convert ContinuousAt.tendsto _; simp [zero]; fun_prop).eventually id] with v e
  simp [e, p.ne']

end Arakelov.Locus
