import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.LineTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.FreeModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.TwistedDefects

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open scoped Grand.GradedComplexes
open Product (piece partDeg partDeg_eq coe_partDeg back piece_deg piece_set)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X'.Over} {W : WideMod Y H' R} {m η ε : ℝ}
  {J : Finset ι} {θ : ι → ℚ} {i : ι} {L : Scale f H H' n} {z : Windows (Fintype.card ι * (d' + 1))}

variable {r N : ℕ} {l : Stage r} in
theorem IsTestValue.div {a t σ} (h : IsTestValue l N a t σ) (p : 0 < a) : IsTestValue l N 1 (t · / a) (σ · / a) := by
  have k {x y} (l : |x| ≤ a * y) : |x / a| ≤ 1 * y := by rwa [abs_div, abs_of_pos p, one_mul, div_le_iff₀' p]
  refine ⟨fun _ _ => by rw [h.sum, add_div], ?_, ?_, ?_⟩ <;> simp only [← sub_div]
  exacts [fun φ l => k (h.near φ l), fun q l => k (h.rows q l), fun φ ψ z a b c l => k (h.add φ ψ z a b c l)]

namespace Scale

theorem excess {x : ℝ} (l : ∀ i, f.lines.breadth i L.pol ≤ 2 * 4 ^ n + x) :
    (partDeg L.fits univ L.pol - L.pol).1 ∈ Set.Icc 0 (x • L.fits.ends.1) := by
  have ends : L.fits.ends.1 = ∑ e, pole f.υ e := Submodule.coe_sum ..
  have same : partDeg L.fits univ L.fits.ends = L.fits.ends := by
    have : f.slope L.fits.ends = 1 := by rw [ends, map_sum]; exact (sum_congr rfl fun e _ => f.lines.slope_pole e).trans (univ_sum_single 1)
    simp only [partDeg_eq, L.fits.mid_ends, map_zero, zero_add, this, Pi.one_apply, one_smul]; exact (Fintype.sum_prod_type _).symm
  obtain ⟨D, e⟩ : ∃ D, L.pol - (4 ^ n : ℝ) • L.fits.ends = D := ⟨_, rfl⟩
  replace l i : f.slope D (i, true) + f.slope D (i, false) ≤ x := (f.lines.breadth_eq i D).ge.trans <| by
    rw [← e, map_sub, map_smul, L.fits.breadth_ends, smul_eq_mul]; linarith only [l i]
  have cv : IsConvex D.1 := e ▸ L.nef
  rw [show partDeg L.fits univ L.pol - L.pol = partDeg L.fits univ D - D by rw [← e, map_sub, map_smul, same, sub_sub_sub_cancel_right], Submodule.coe_sub, coe_partDeg,
    Product.part, ← Fintype.sum_prod_type fun e => f.slope D e • pole f.υ e]
  refine ⟨sub_nonneg.2 (f.lines.le_prod cv), sub_le_iff_le_add'.2 ((add_le_add (f.lines.prod_le cv) le_rfl).trans ?_)⟩
  rw [add_assoc, ← sum_add_distrib, ends, smul_sum]
  exact add_le_add le_rfl (sum_le_sum fun (i, b) _ => (add_smul ..).ge.trans (smul_le_smul_of_nonneg_right (by cases b; exacts [l i, (add_comm ..).trans_le (l i)]) le_sup_right))

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

theorem mem_of_dom {a} (dom : Dom (X'.self.all.rich H') (((z.M : ℕ) : ℝ) • L.pol) a) : a ∈ L.rows z := Dom.of_le (x := (z.M : ℕ)) L.nef_wide
  (dom.mono (by rw [← smul_sub, wide, add_sub_cancel_left]; exact PointedCone.smul_mem _ (by simp) L.convex_up)) (le_mul_of_one_le_left (by simp) (by simp))

theorem twisted_act {a b x} (m : x ∈ X'.self.all.deg H' (b - a)) : ((f.moving Y univ).twisted W).act a b x = by' W a b ((f.moving Y univ).ring (X'.self.all.value x)) :=
  (congrArg _ (of_value m).symm).trans (Map.res_act _ _ (value_mem m))

theorem IsPlain.isFair_twisted_of_flaw_le (h : L.IsPlain z W m η) (k : ∀ j ∈ Icc 1 z.N, koszulHomologyLength₃ L.ample.axes ((f.moving Y univ).twisted W) (j • L.pol) ≤ ε) :
    IsNearlyRegularModule (L.stage R) z.N ((f.moving Y univ).twisted W) ε := by
  have row {c} (o : c ∈ (L.stage R).window z.N) : c ∈ L.rows z := mem_of_dom (dom_window (le_self_add.trans z.le) o)
  refine ⟨fun y m j _ => ?_, fun ε p => (h.thick L.nonneg p).mono fun θ l s (u : _ = _) mem (c : Deg H') first second => ?_, ⟨m, fun c o => h.len_le (row o)⟩, k⟩
  · refine (twisted_act (by rw [add_sub_cancel_left]; exact y.mem)).trans ?_
    rw [f.ring_pull Y (Frame.value_central y.central) (L.old y m).2]; exact h.kill m (add_sub_cancel_left ..)
  change len (W.obj (c + θ • L.pol)) ≤ rank (GrMod.act _ c (c + θ • L.pol) s) + ε
  rw [twisted_act (by rwa [add_sub_cancel_left]), u, map_one]
  linarith! only [(isoError_eq_sub _).ge.trans (l c (row first) _ (add_sub_cancel_left ..)), rank_le_src (by' W c (c + θ • L.pol) 1)]

theorem IsPlain.last {τ σ A ℓ v} {δ : ℝ} {x : ℚ} (h : L.IsPlain z W m η) (w : IsTestValue (L.stage R) z.N 1 τ σ) (blind : BlindSmallOnKilledModules z.N (L.stage R) A ℓ σ (L.endEquationSquare univ x))
    (leak : 0 ≤ ℓ ∧ ℓ * m ≤ ε) (A0 : 0 ≤ A)
    (top : z.N + d' + 1 ≤ z.M) (short : 0 ≤ δ ∧ (z.M : ℕ) * δ ≤ x ∧ (9 * x : ℝ) ≤ 4 ^ n) (l : ∀ i, f.lines.breadth i L.pol ≤ 2 * 4 ^ n + δ)
    (flaws : ∀ j ∈ Icc 1 z.N, koszulHomologyLength₃ L.ample.axes ((f.moving Y univ).twisted W) (j • L.pol) ≤ ε) (ε0 : 0 ≤ ε) (eq : σ ((f.moving Y univ).twisted W) = v)
    (level : ∀ j ∈ Icc 1 (z.M : ℕ), IsLevel W ((x : ℝ) • L.fits.endsOn univ) (partDeg L.fits univ (j • L.pol) + back L.fits 0) ε) :
    |σ (lasting (L.endEquationSquare univ x) ((piece Y L.fits (z.period n) univ 0 0).mod W)) - v| ≤ (z.N + (A + 1) * (1 + weight d')) * ε := by
  have x0 : (0 : ℝ) ≤ x := (mul_nonneg (Nat.cast_nonneg _) short.1).trans short.2.1
  obtain ⟨q, e, deg, ring, set⟩ : ∃ q, piece Y L.fits (z.period n) univ 0 0 = q ∧ (∀ a, q.deg a = partDeg L.fits univ a + back L.fits 0) ∧ q.ring = (f.moving Y univ).ring ∧
    ∀ a, q.set a = .univ := ⟨_, rfl, fun _ => rfl, rfl, by simp [cellOn]⟩
  simp only [show back L.fits 0 = 0 by simp [back], add_zero] at deg level
  have above {a : Deg H'} (c : IsConvex a.1) : a.1 ≤ q.deg a := (f.lines.le_prod c).trans_eq (by rw [deg, coe_partDeg, Fintype.sum_prod_type]; rfl)
  have one {a b : Deg H'} (l : a.1 ≤ b) : 1 ∈ Y.wideSec ↑(b - a) := Y.wide.one (sub_nonneg.2 l)
  have whole a : q.proj W a ≫ q.incl W a = 𝟙 _ := by rw [q.proj_incl, set, Set.indicator_univ, map_one, by_one]
  obtain ⟨Z, u, φ, k⟩ := exists_graph (M := (f.moving Y univ).twisted W) (N := q.mod W) (Δ := {a | IsConvex a.1}) (fun a => by' W a (q.deg a) 1 ≫ q.proj W a) fun a x b y s m => by
    rw [← cancel_mono (q.incl W b), twisted_act m]
    obtain ⟨s, n, rfl⟩ := exists_of m
    simp only [Category.assoc, q.act_incl W n, reassoc_of% whole, whole, Category.comp_id, value_of n]
    rw [by_by W (one (above x)) (q.mem n), mul_one, ring]; exact (by_by W ((f.moving Y univ).mem_all n) (one (above y))).trans (congrArg _ (one_mul _))
  have g0 := smul_nonneg x0 (endsOn_nonneg L.fits univ)
  obtain ⟨y, name, value, double⟩ : ∃ y, L.endEquationSquare univ x = y ∧ X'.self.all.value y.x = 1 ∧ y.g = 2 • (x : ℝ) • L.fits.endsOn univ :=
    ⟨_, rfl, by rw [Grand.GradedComplexes.mul_x, map_mul, value_form (a := (x : ℝ) • L.fits.endsOn univ) g0, one_mul], (two_smul ..).symm⟩
  rw [name] at blind; rw [e, name]
  obtain ⟨T, ψ, i, square⟩ : ∃ (T : _) (ψ : _ ⟶ T) (i : _), IsPushout u (φ ≫ toScalarImage y _) ψ i := ⟨_, _, _, .of_hasPushout ..⟩
  have iso (j : ℕ) : IsIso (i.app (j • L.pol)) := (square.map (GrMod.eval _ _ (j • L.pol))).isIso_inr_of_isIso (k _ (nsmul_mem L.ample.nef j)).1
  rw [show σ (lasting y (q.mod W)) = σ T by simpa [sub_eq_zero] using w.near (η := 0) i fun j _ => (isoError_of_isIso (i.app (j • L.pol))).le]
  refine (w.stable blind A0 le_rfl (h.isFair_twisted_of_flaw_le flaws) ⟨flaws, by rwa [eq, sub_self, abs_zero]⟩ ψ ⟨leak.1, fun j o =>
    (mul_le_mul_of_nonneg_left (h.len_le (mem_of_dom (dom_window (le_self_add.trans z.le) (mem_window o)))) leak.1).trans leak.2⟩ fun j o => ?_).value
  replace o := Icc_subset_Icc_right top o
  have convex : j • L.pol - y.g ∈ (X'.self.all.rich H').nef := nef_trans (nef_sub L.ample.nef (mem_Icc.1 o).1) <| by
    convert add_mem L.nef ((X'.self.all.rich H').nef.smul_mem (r := (4 ^ n - 2 * x : ℝ)) (x := L.fits.ends) (by linarith only [short, x0]) L.fits.convex_ends) using 1
    rw [double, endsOn_univ]; module
  have close : (q.deg (j • L.pol) - j • L.pol).1 ≤ ((x : ℝ) • L.fits.endsOn univ).1 := by
    rw [endsOn_univ, show q.deg (j • L.pol) - j • L.pol = (j : ℝ) • (partDeg L.fits univ L.pol - L.pol) by rw [deg, map_nsmul]; module]
    exact ((smul_le_smul' (Nat.cast_le.2 (mem_Icc.1 o).2) (excess l).2 (Nat.cast_nonneg _) (excess l).1).trans_eq (smul_smul ..)).trans
      (smul_le_smul_of_nonneg_right short.2.1 (endsOn_univ L.fits ▸ endsOn_nonneg L.fits univ))
  have fix : partDeg L.fits univ ((x : ℝ) • L.fits.endsOn univ) = (x : ℝ) • L.fits.endsOn univ := by rw [map_smul, partDeg_endsOn]
  replace level := deg _ ▸ level j o; replace iso := iso j
  replace g0 : 0 ≤ ((x : ℝ) • L.fits.endsOn univ).1 := g0
  dsimp only [stage]
  generalize j • L.pol = c, (x : ℝ) • L.fits.endsOn univ = g at convex close fix level iso g0 double
  replace convex : IsConvex (c - y.g).1 := convex
  obtain ⟨_, graph⟩ := k _ convex
  have low : q.deg (c - y.g) = q.deg c - 2 • g := by rw [deg, deg, double, map_sub, map_nsmul, fix]
  have high : q.deg (c + y.g) = q.deg c + 2 • g := by rw [deg, deg, double, map_add, map_nsmul, fix]
  have start := low ▸ above convex
  have size : len (T.obj c) ≤ onward W g (q.deg c) := by
    rw [← len_congr (asIso (i.app c)), len_lasting, ← rank_comp_mono _ (q.incl W _), q.act_one value (add_sub_cancel_left ..)]
    exact (rank_comp_le_right ..).trans (rank_by_le W le_rfl (le_add_of_nonneg_right g0) (by rw [high, two_smul, ← add_assoc]; exact le_add_of_nonneg_right g0))
  have first : rank (((f.moving Y univ).twisted W).act (c - y.g) c y.x) ≤ onward W g (q.deg c - 2 • g) := by
    rw [twisted_act (by rw [sub_sub_cancel]; exact y.mem), value, map_one]
    exact rank_by_le W start (le_add_of_nonneg_right g0) (by rw [show q.deg c - 2 • g + g = q.deg c - g by module]; exact sub_le_comm.1 close)
  have second : onward W (5 • g) (q.deg c - 3 • g) ≤ rank (((f.moving Y univ).twisted W).act (c - y.g) c y.x ≫ ψ.app c) := by
    have far : (q.deg (c - y.g)).1 ≤ q.deg (c + y.g) := by rw [low, high]; exact (sub_le_self _ (nsmul_nonneg g0 2)).trans (le_add_of_nonneg_right (nsmul_nonneg g0 2))
    rw [ψ.comm, ← rank_epi_comp (u.app _), ← GrMod.comp_app_assoc, square.w, ← GrMod.Hom.comm, GrMod.comp_app, ← Category.assoc, rank_comp_mono, GrMod.comp_app, ← Category.assoc,
      rank_lasting, φ.comm, ← graph, ← rank_comp_mono _ (q.incl W _)]
    simp only [Category.assoc]
    rw [rank_epi_comp, q.act_one value (add_sub_cancel_left ..), q.act_one_assoc value (sub_sub_cancel ..), reassoc_of% whole,
      by_by W (one (low ▸ sub_le_self _ (nsmul_nonneg g0 2))) (one (high ▸ le_add_of_nonneg_right (nsmul_nonneg g0 2))), one_mul, by_by W (one (above convex)) (one far), one_mul]
    exact rank_by_le W (by rw [double, succ_nsmul' g 2, ← sub_sub]; exact sub_le_sub_right (sub_le_comm.1 close) _) ((above convex).trans far)
      (le_of_eq (congrArg _ (by rw [high]; module)))
  rw [IsLevel] at level; linarith! only [level, size, first, second]

end Scale

theorem exists_twist (z : Windows (Fintype.card ι * (d' + 1))) (room : z.N + Fintype.card ι * (d' + 1) + d' < z.M) {A β : ℝ} (A0 : 0 ≤ A) (β0 : β ∈ Set.Ioc 0 1) (p : 0 < ε) :
    ∃ δ > 0, ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Ring R] [Algebra ℚ R] [BigLength R] {d n} {X : Summit.Model P d} {X' : Summit.Model P' d'}
    {f : Product ι X X'} {H H'} {Y : X'.Over} {L : Scale f H H' n} {W : WideMod Y H' R} {m η a ℓ τ σ ν}, L.IsPlain z W m η → η ≤ δ * m → IsTestValue (L.stage R) z.N a τ σ → 0 < a →
    BlindSmallOnKilledModules z.N (L.stage R) (a * A) ℓ σ ((X'.self.all.cox H').form ((β * 4 ^ n) • L.fits.ends)) → 0 ≤ ℓ ∧ ℓ * m ≤ η →
    (∀ j ∈ Icc 1 z.N, koszulHomologyLength₃ L.ample.axes ((f.moving Y univ).twisted W) (j • L.pol) ≤ δ * m) →
    (∀ i, f.lines.breadth i L.pol ≤ 2 * 4 ^ n + δ * 4 ^ n) → AreSlopes (z.period n : ℕ) ν →
    (∀ θ : ι → ℚ, (∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) →
      letI F := ((f.shift Y).cornerAt L.fits (z.period n) (fun e => bif e.2 then 0 else -θ e.1) (rowsAt L.fits W (back L.fits θ))).mod
      (∀ j ∈ Icc 1 (z.N + Fintype.card ι * (d' + 1)), koszulHomologyLength₃ L.ample.axes F (j • L.pol) ≤ δ * m) ∧ |σ F - ν ∅ θ| ≤ a * (δ * m)) →
    |σ ((f.moving Y univ).twisted W) - ν univ 0| ≤ a * (ε * m) := by
  obtain ⟨γ, γ0, total⟩ := exists_pos_mul_lt p (z.N + (A + 1) * (1 + weight d') + plateauCostConstant d' z.N A)
  obtain ⟨α, α0, scale⟩ := Scale.exists_scale z γ0 (div_pos β0.1 (by simp : (0 : ℝ) < 9))
  obtain ⟨δ, δ0, lines⟩ := Scale.exists_lines z (by omega) A0 β0 univ γ0 α0
  obtain ⟨κ, κ0 : 0 < κ, one, two, three, four⟩ := (Eventually.and (f := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin (nhdsWithin_le_nhds ((eventually_le_nhds γ0).and
    ((eventually_le_nhds α0).and ((eventually_le_nhds δ0).and (eventually_le_nhds (div_pos α0 (Nat.cast_pos.2 z.M.pos)))))))).exists
  refine ⟨κ, κ0, fun {P P' R} _ _ _ _ _ _ {d n X X' f H H' Y L W m η a ℓ τ σ ν} h little w a0 blind leak flaws wide slopes rows => ?_⟩
  have m0 := h.nonneg.1
  replace blind : BlindSmallOnKilledModules z.N (L.stage R) A ℓ (σ · / a) _ := fun M η u v k l => by rw [abs_div, abs_of_pos a0, div_le_iff₀' a0, ← mul_assoc]; exact blind u v k l
  have box i : ((0 : ι → ℚ) i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2) := by simp; positivity
  obtain ⟨x, mem, level⟩ := scale h (by grw [little, two]) univ (fun _ => 0) fun _ => box
  have first := (lines (ν := (ν · · / a)) h (w.div a0) blind leak (fun J θ i t a b => by rw [← sub_div, ← mul_div_assoc, slopes J θ i t a b, mul_div_assoc]) (κ * m)
    ⟨little, by grw [three]⟩ (fun θ s x => by
      obtain ⟨ψ, _⟩ := exists_free L.fits (W := W) (θ := θ) (.refl _) (z.period n) x
      refine ⟨fun j o => (defect_le_add_of_isoError_le (η := 0) ψ fun _ _ => (isoError_of_isIso _).le).2.trans (by rw [mul_zero, add_zero]; exact (rows θ s).1 j o), ?_⟩
      have same := w.near (η := 0) ψ fun _ _ => (isoError_of_isIso _).le
      simp only [mul_zero, abs_nonpos_iff, sub_eq_zero] at same
      rw [← same, ← sub_div, abs_div, abs_of_pos a0, div_le_iff₀' a0]; exact (rows θ s).2) 0 box (by simp) x mem (level true) 0).value
  have second := h.last (ε := γ * m) (w.div a0) (Scale.blind_endEquationSquare blind (le_trans (by positivity) mem.1) mem.2 _) ⟨leak.1, by grw [leak.2, little, one]⟩ A0 (by omega)
    ⟨by positivity, by grw [four, ← mem.1]; exact le_of_eq (by field_simp), by grw [mem.2, β0.2]; exact le_of_eq (by ring)⟩ wide (fun j o => (flaws j o).trans (by grw [one]))
    (by positivity) rfl (level true)
  have l := (abs_sub_le ..).trans (add_le_add ((abs_sub_comm ..).trans_le second) first)
  grw [← sub_div, abs_div, abs_of_pos a0, ← add_mul, ← mul_assoc, total.le] at l
  exact (div_le_iff₀' a0).1 l

end FormsAsCovers.Summit.Far.Line
