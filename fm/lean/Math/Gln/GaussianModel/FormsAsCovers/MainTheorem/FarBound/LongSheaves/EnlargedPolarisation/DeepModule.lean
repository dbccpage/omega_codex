import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open FormsAsCovers.Language.Thick (coh)

variable (d : ℕ) [NeZero d] {K : ℝ}

set_option maxHeartbeats 1000000 in
theorem exists_deep_losses (z : 0 ≤ K) : ∀ᶠ K' : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {p : Deg H} {𝒵 ω s} {E : Y.Cx H}, X.IsBig H → IsAmple (Y.all.rich H) p → Transport.IsFine 𝒵 (K' • p) E →
    Transport.HasModulus p ω s E → Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ M : Y.Mod H, IsDeep p K (s * ω ·) 𝒵 M s ∧ (∀ a, In K p a → dim M a = E.obj.chi a) ∧
      ∀ a v t, dim M a ≤ reach M a (a + v) t + Transport.lossAt a (a + v) (Y.all.of v t) E := by
  filter_upwards [eventually_ge_atTop (13 * ((2 * d + 3) * (K + d + 2)))] with K' far P _ X Y H p 𝒵 ω s E big am fine mod lim
  have cp := cvx am
  have d0 := d.cast_nonneg (α := ℝ)
  have sub {a} (i : In (K + d + 3) p a) : In (13 * ((2 * d + 3) * (K + d + 2))) p a := i.mono cp (by nlinarith)
  obtain ⟨M, m, _, lies, thick, -, ex⟩ := (fine.of_subset (k := (13 : ℝ) • ((2 * d + 3) * (K + d + 2)) • p) fun a i => In.mono (by rwa [smul_smul] at i) cp far).exists_module
    (am.smul (by positivity))
  obtain ⟨o, eq⟩ : ∃ o, o = -((K + d + 2) • p) := ⟨_, rfl⟩
  have low : In (K + d + 2) p o := eq ▸ (In.of (cp.smul (by positivity)) Cvx.zero.congr).neg
  have bij {a} (i : In (K + d + 1) p a) : Function.Bijective ((fromGrown M o big).app a) := ⟨Subtype.val_injective, fun v => ⟨⟨v, (grown_top big (thick _)
    (ample_of am one_pos (i.1.congr (by rw [eq]; module)) Y) fun 𝔸 same x y =>
      have step : In (2 * (K + d) + 3) p 𝔸.h := .of x ((y.add i.2).congr (by rw [eq]; module))
      ex 𝔸 same (((low.add (step.smul d0).neg).mono cp (by nlinarith)).congr (K := (2 * d + 3) * (K + d + 2)))
        (((low.add step).mono cp (by nlinarith)).congr (K := (2 * d + 3) * (K + d + 2)))).ge trivial⟩, rfl⟩⟩
  have same {a} (i : In (K + d + 1) p a) : dim (grown M o big) a = len ((coh 0 E).obj a) :=
    (dim_of_iso _ ((ConcreteCategory.isIso_iff_bijective _).2 (bij i))).symm.trans ((m.dim_eq a).trans (one_mul _))
  have ker (a v t) : dim (grown M o big) a ≤ reach (grown M o big) a (a + v) t + Transport.lossAt a (a + v) (Y.all.of v t) E := by
    have x := Transport.isoError_le_lossAt 0 a (a + v) (Y.all.of v t) E
    have y := m.reach_eq a (a + v) t
    rw [isoError_eq] at x; rw [add_sub_cancel_left] at y
    linarith [ker_grown (M := M) (o := o) big a (a + v) t, m.dim_eq a, m.dim_eq (a + v), reach_le_right (a := a) (s := t) (m.finite (a + v))]
  have row {n} (l : n ≤ d) : In (K + d + 1) p (n • p) := ((In.of (K := n) (cp.smul n.cast_nonneg) Cvx.zero.congr).mono cp (by rify at l; linarith)).congr
  have range {a} (i : In K p a) : In K' p a := (sub (i.mono cp (by linarith))).mono cp far
  refine ⟨grown M o big, ⟨isPlain_grown big fun a => ?_, areThick_grown big (thick _), fun a ε q => ?_, fun g k => ⟨k.axes, rfl, Transport.Same.left, fun a x y => ?_⟩,
    le_trans (Finset.sum_le_sum fun n i => (same (row (Finset.mem_range_succ_iff.1 i))).trans_le (Transport.len_le_row ..)) ((Transport.size_eq_sum ..).ge.trans mod.size),
    fun n l θ i t j u => (ker ..).trans (add_le_add le_rfl (le_trans ?_ ((Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, t, j, u, rfl⟩ (of_mem ..)).trans (mod.thin θ i)))),
    fun w i _ a b x y e => ?_⟩, fun a i => (same (i.mono cp (by linarith))).trans (eq_of_abs_sub_nonpos ((Transport.Frame.abs_chi_le E a).trans (fine.regular.irreg (range i)).le)).symm, ker⟩
  · obtain ⟨x, i, pos⟩ := ((am.eventually a).and (eventually_gt_atTop 0)).exists
    filter_upwards [Metric.closedBall_mem_nhds 0 (inv_pos.2 pos)] with t l
    have k : In (|t| * x) p (t • a) := by
      have := In.smul (K := x) i (abs_nonneg t)
      obtain e | e := abs_choice t
      exacts [this.congr (by rw [e]), this.neg.congr (by rw [e]; module)]
    exact lies _ (by rw [smul_smul]; exact sub ((low.add k).mono cp (by linarith [show |t| * x ≤ 1 from (le_inv_mul_iff₀' pos).1 ((mem_closedBall_zero_iff.1 l).trans (mul_one _).ge)])))
  · obtain ⟨x, i⟩ := (am.eventually a).exists
    obtain ⟨θ, l, m⟩ := ((((lim.const_mul s).const_mul (Transport.cost d x)).eventually_le_const (u := ε) (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
    have k : Kernels (grown M o big) a (θ • p) ε := fun t j u => (ker ..).trans (add_le_add le_rfl ((Transport.cost_lossAt_le_const_mul_loss am.nef i ..).trans ((mul_le_mul_of_nonneg_left
      ((Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, t, j, u, rfl⟩ (of_mem ..)).trans (mod.thin θ m)) (Transport.cost_twist_constant_pos ..).le).trans l)))
    exact (eventually_narrow am m.1).mono fun δ c => k.anti (finite_grown big _) (show Cvx _ from c.2.congr)
  · replace x : In K p a := x
    replace y : In K p (a + (d + 1) • g) := y
    refine isExactAt_of_bijective (fromGrown M o big) (fun U => bij ?_) (ex _ inferInstance (x.mono cp (by nlinarith)) (y.mono cp (by nlinarith)))
    have l : (U.card : ℝ) / (d + 1) ≤ 1 := div_le_one_of_le₀ (mod_cast card_finset_fin_le U) (by positivity)
    exact (((x.smul (sub_nonneg.2 l)).add (y.smul (x := U.card / (d + 1)) (by positivity))).mono cp (by linarith)).congr (by rw [k.axes_h]; match_scalars <;> field_simp; ring)
  · rw [Transport.loss_eq_sum]
    exact Finset.single_le_sum (f := fun n => Transport.lossAt (n • p) (n • p + θ • p) _ E) (fun _ _ => (isoError_nonneg _).trans (Transport.isoError_le_lossAt 0 ..)) (Finset.mem_range_succ_iff.2 l)
  have iso {a} (i : In K p a) := (ConcreteCategory.isIso_iff_bijective _).2 (bij (i.mono cp (by linarith)))
  rw [← reach_of_iso _ (iso x) (iso y), m.reach_eq, fine.lies.kills w i a (range x) b (range y) e, mul_zero]

end FormsAsCovers.Summit.Robustness.Covers
