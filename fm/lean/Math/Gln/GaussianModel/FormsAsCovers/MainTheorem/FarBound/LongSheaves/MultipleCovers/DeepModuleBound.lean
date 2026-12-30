import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Covers.Wide

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open FormsAsCovers.Language.Thick (coh)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H} {K : ℝ} {s : Y.Ring}

theorem reach_le_of_injective {M N : Y.Mod H} (f : M ⟶ N) (inj : Function.Injective (f.app b).hom) (fin : elen (N.obj b) ≠ ∞) : reach M a b s ≤ reach N a b s := by
  refine ENNReal.toReal_mono (Rk_row_ne_top fin _ _) ((Rk.map_eq inj ..).ge.trans (Rk.mono ?_ bot_le))
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨_, congr($(f.comm a b (Y.all.of (b - a) s)) v).symm⟩

variable (X) in
set_option maxHeartbeats 1200000 in
theorem exists_deep_wide (z : 0 ≤ K) : ∀ᶠ K' : ℝ in atTop, ∀ {Y : X.Over} {H} {p : Deg H} {𝒵 ω s} {E : Y.Cx H}, X.IsBig H → IsAmple (Y.all.rich H) p → Transport.IsFine 𝒵 (K' • p) E →
    Transport.HasModulus p ω s E → Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ M : Y.Mod H, IsDeep p K (s * ω ·) 𝒵 M s ∧ (∀ a, In K p a → dim M a = E.obj.chi a) ∧
      (∀ a b, reach M a b 1 ≤ RamanujanBound.rank ((coh 0 E).act a b (Y.all.of (b - a) 1))) ∧
      ∀ a, In K p a → ∀ v, dim M a + dim M (a + v) - 2 * reach M a (a + v) 1 ≤ Transport.lossAt a (a + v) (Y.all.of v 1) E := by
  filter_upwards [eventually_ge_atTop (13 * ((2 * d + 3) * (K + d + 2)))] with K' far Y H p 𝒵 ω s E big am fine mod lim
  have cp := cvx am
  have d0 := d.cast_nonneg (α := ℝ)
  have sub {a} (i : In (K + d + 3) p a) : In (13 * ((2 * d + 3) * (K + d + 2))) p a := i.mono cp (by nlinarith)
  have short := fine.of_subset (k := (13 : ℝ) • ((2 * d + 3) * (K + d + 2)) • p) fun a i => In.mono (by rwa [smul_smul] at i) cp far
  obtain ⟨⟨_, m₀, -, -, thick, -⟩, M, f, m, _, lies, null⟩ := And.intro (short.exists_module (am.smul (by positivity))) (exists_hull (Transport.Frame.finite_rowsOf E))
  replace m : Transport.Frame.Scales 1 E M := ⟨zero_le_one, m, fun _ => Rk.ne_top _ _⟩
  replace lies (a i) := lies a (short.lies.rows i)
  replace thick := areThick_multiple (thick _) (w := 1) (fun _ _ _ _ a b x => by rw [m.2 a b x, m₀.2 a b x, one_mul, one_mul]) le_rfl m₀.3 m.3
  have ex (𝔸) (_ : Transport.Same (Y.all.axes H) 𝔸) {a} (u : In ((2 * d + 3) * (K + d + 2)) p a) (v : In ((2 * d + 3) * (K + d + 2)) p (a + (d + 1) • 𝔸.h)) : IsExactAt 𝔸 M a :=
    Transport.Frame.isExactAt_of_defect (A := Y.all.rich H) u v fun a w => (Transport.Frame.gap_eq 𝔸 m.3 a).1.trans
      (ENNReal.ofReal_eq_zero.2 (by simpa using (m.gap_le fun p l => (short.regular.irreg (w p l)).le).2))
  obtain ⟨o, eq⟩ : ∃ o, o = -((K + d + 2) • p) := ⟨_, rfl⟩
  have low : In (K + d + 2) p o := eq ▸ (In.of (cp.smul (by positivity)) Cvx.zero.congr).neg
  have bij {a} (i : In (K + d + 1) p a) : Function.Bijective ((fromGrown M o big).app a) := ⟨Subtype.val_injective, fun v => ⟨⟨v, (grown_top big thick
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
  have less a b := reach_le_of_injective (a := a) (s := 1) (fromGrown M o big) Subtype.val_injective (m.finite b)
  have loss a (i : In K p a) v : dim (grown M o big) a + dim (grown M o big) (a + v) - 2 * reach (grown M o big) a (a + v) 1 ≤ Transport.lossAt a (a + v) (Y.all.of v 1) E := by
    have x := Transport.isoError_le_lossAt 0 a (a + v) (Y.all.of v 1) E
    have y := m.reach_eq a (a + v) 1
    have w := less (a + v) (a + v)
    rw [isoError_eq] at x; rw [add_sub_cancel_left] at y; rw [reach_one, reach_one] at w
    linarith [ker_grown (M := M) (o := o) big a (a + v) 1, m.dim_eq a, m.dim_eq (a + v), same (i.mono cp (by linarith))]
  have row {n} (l : n ≤ d) : In (K + d + 1) p (n • p) := ((In.of (K := n) (cp.smul n.cast_nonneg) Cvx.zero.congr).mono cp (by rify at l; linarith)).congr
  have range {a} (i : In K p a) : In K' p a := (sub (i.mono cp (by linarith))).mono cp far
  refine ⟨grown M o big, ⟨isPlain_grown big fun a => ?_, areThick_grown big thick, fun a ε q => ?_, fun g k => ⟨k.axes, rfl, Transport.Same.left, fun a x y => ?_⟩,
    le_trans (Finset.sum_le_sum fun n i => (same (row (Finset.mem_range_succ_iff.1 i))).trans_le (Transport.len_le_row ..)) ((Transport.size_eq_sum ..).ge.trans mod.size),
    fun n l θ i t j u => (ker ..).trans (add_le_add le_rfl (le_trans ?_ ((Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, t, j, u, rfl⟩ (of_mem ..)).trans (mod.thin θ i)))),
    fun w i _ a b x y e => ?_⟩, fun a i => (same (i.mono cp (by linarith))).trans (eq_of_abs_sub_nonpos ((Transport.Frame.abs_chi_le E a).trans (fine.regular.irreg (range i)).le)).symm,
    fun a b => (less a b).trans_eq ((m.reach_eq ..).trans (one_mul _)), loss⟩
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

end FormsAsCovers.Summit.Robustness.Covers.Wide
