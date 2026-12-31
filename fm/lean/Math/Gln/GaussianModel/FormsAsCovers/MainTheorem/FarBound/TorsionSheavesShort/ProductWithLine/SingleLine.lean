import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequenceAndBoundaryBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Main Fibres Joint
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open Spare (IsTest HasBound)

private abbrev dimension {P : Type} [Divisors P] {d : ℕ} (_ : Summit.Model P d) : ℕ := d

variable {G : Given} {C : Choices G} [C.HasGrids] {a : FormsAsCovers.Summit.Main.Choices.signs} (long : IsSound (C.oneFactorWithLines a)) (short : IsSound (C.shortWing a))
include long short

set_option maxHeartbeats 800000 in
theorem isSlope (s : ℝ) (b : Bool) {U Z B} (test : IsTest C.total.line (Pick.test (w := C.shortWing a) ⟨[(_, b)], rfl⟩ s) U Z B) :
    Spare.IsSlope C.total.line (Pick.test (w := C.shortWing a) ⟨[(_, b)], rfl⟩ s) (Pick.test (w := C.oneFactorWithLines a) ⟨[(_, b)], rfl⟩ s) (exp s) := by
  have left := isValid_and_hasSomeNorm_of_mem_raw short s ⟨[(_, b)], rfl⟩; have right := isValid_and_hasSomeNorm_of_mem_raw long s ⟨[(_, b)], rfl⟩
  have e : (raw (C := C) s [((id, (a : ℂ)), b)]).map (fun x => (x.1.pull Prod.fst, x.2 ∘ Prod.fst)) = raw (C := C) (P := (C.T.P × ℝ) × ℝ) s [((Prod.fst, (a : ℂ)), b)] := by
    simp only [raw, List.map_singleton, Exact.Class.pull_pull]; rfl
  have same := exact_pull (σ := (Prod.fst : (C.T.P × ℝ) × ℝ → _)) (l := []) (fun x m => ⟨(left x m).1, (left x m).2.1, (right (x.1.pull Prod.fst, x.2 ∘ Prod.fst)
    ((congrArg (_ ∈ ·) e).mp (List.mem_map_of_mem m))).2.1⟩) (band_mem_div (C.shortWing a) s) (List.forall_mem_append.2 ⟨List.forall_mem_map.2 (left · · |>.2.2), nofun⟩) C.total.line C.total.line.line
  obtain ⟨L, big, same, ring⟩ := exists_big_polar C.total.line (same.and test.same)
  have deg {P : Type} [Divisors P] {u : P → ℝ} (c : IsConvex u) := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  refine ⟨_, deg L.2, ?_⟩
  filter_upwards [same, deg (Exact.Pulls.fst L.2), Robustness.Link.eventually_spare (dimension C.one) (Submodule.smul_mem _ (exp s) (FormsAsCovers.Summit.Fibres.Lifting.unit_snd (P := C.T.P × ℝ)))]
    with H' same low point H mH large dom n v ev N N0 Y E thick
  have key (v) : Pick.test (w := C.shortWing a) ⟨[(_, b)], rfl⟩ s H N (fun a => E.obj.chi ((Spare.old Y dom).deg a + v)) =
      N * Prime.exact (dimension C.one) (placeClassProfile (C.oneFactorWithLines a) s) (raw (C := C) s [((Prod.fst, (a : ℂ)), b)]) [] H' (E.obj.chi <| · + v) := by
    obtain ⟨F, x, y, twist, chi⟩ := Spare.exists_thick (H := L) low thick v
    have := same _ (fun _ => rfl) F _ x y chi
    rw [Transport.value, Transport.value, chi, twist, e] at this
    exact (ring big mH large N N0 _).symm.trans (congrArg₂ (· * ·) (pow_one N) this)
  have zero := key 0
  simp only [add_zero] at zero
  rw [key, zero, ← mul_sub, point (X := C.total.line.line) E (c := n / exp s) (ev.trans (funext fun q => by
    dsimp; rw [← mul_zero (exp s), ← mul_max_of_nonneg _ _ (exp_pos s).le, mul_zero]; field_simp))]
  have arith (x : ℝ) : N * (n / exp s * x) = n / (N * exp s) * (N ^ 2 * x) := by field_simp
  exact arith _

set_option maxHeartbeats 1600000 in
theorem HasFive.single (five : HasFive (C.oneFactorWithLines a)) (s : ℚ) (b : Bool) {Z} (m : Z ∈ C.total.line.lows (pencils (C.shortWing a))) (le : pencils (C.shortWing a) ≤ Z)
    (above : IsConvex (Z - (walls (C.shortWing a) s).sum)) : ∃ δ > 0, ∃ U, IsConvex U ∧ ∃ R ≥ (1 : ℝ), ∀ ε > 0, ∀ᶠ j in atTop,
      HasBound C.total.line (Pick.test (w := C.shortWing a) ⟨[(_, b)], rfl⟩ s) δ U (R • Z) (core (C.shortWing a) s [] j) ε := by
  have e0 := exp_pos s
  have eq (q) : pencils (C.oneFactorWithLines a) q = pencils (C.shortWing a) q.1 + max q.2 0 := by simp [pencils, Fin.sum_univ_succ]; ring
  have low : (fun x => Z x.1 + (exp s + 1) * |x.2|) ∈ C.one.lows (pencils (C.oneFactorWithLines a)) := (C.one.lows _).add_mem (x := Z ∘ Prod.fst) ⟨Exact.Pulls.fst m.1, (m.2.1 ·.1),
    m.2.2.imp fun _ k => ⟨k.1, (k.2.pull C.total.line.toLine).mono fun q => sub_le_sub_right (mul_le_mul_of_nonneg_left ((omits_shortWing_fst C a).le q) k.1) _⟩⟩
      ((C.one.lows _).smul_mem (by positivity) (Basic.line (C.oneFactorWithLines a) (υ := Prod.snd) (by simp)).2)
  have more : IsConvex ((fun x => Z x.1 + (exp s + 1) * |x.2|) - (walls (C.oneFactorWithLines a) s).sum) := ((IsConvex.add (Exact.Pulls.fst above) Spare.convex_abs).add
    (Divisors.sup_mem (Summit.Line.isConvex_snd (-exp s)) (Summit.Line.isConvex_snd 0))).congr fun x => by
      have : exp s * |x.2| = max (exp s * x.2) 0 + max (-(exp s * x.2)) 0 := by rw [max_zero_add_max_neg_zero_eq_abs_self, abs_mul, abs_of_pos e0]
      simp [walls, units, spare, place, posPart]; linarith only [this]
  obtain ⟨⟨_, first⟩, _, second⟩ := And.intro (Pick.isTest ⟨[(_, b)], rfl⟩ short (isMiddle_shortWing C a) s m above) (Pick.isTest ⟨[(_, b)], rfl⟩ long (isMiddle_level_level C a) s low more)
  obtain ⟨_, first, second⟩ := (first.and second).exists
  obtain ⟨_, pos, _, c, bound⟩ := five.hasBound long (isMiddle_level_level C a) s ⟨[(_, b)], rfl⟩ low
    (fun q => (eq q).trans_le (add_le_add (le _) ((max_le (le_abs_self _) (abs_nonneg _)).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))))) more
  obtain ⟨⟨_, cU, R, R1, A, A0, light⟩, δ, δ0, B, B0, final⟩ := And.intro (Spare.exists_light C.total.line first second (isSlope long short s b first) c pos (by positivity) e0)
    (Spare.exists_bound C.total.line)
  refine ⟨δ, δ0, (final first cU).imp fun _ => .imp_right fun final => ⟨R, R1, fun ε ε0 => (bound (ε / B / A) (by positivity)).mono fun j bound => ?_⟩⟩
  have line := short.line s _ (.head _)
  rw [← mul_div_cancel₀ ε B0.ne', ← mul_div_cancel₀ (ε / B) A0.ne']
  refine final (by positivity) R1 (light (by positivity) ?_ ?_ (Eq.subst (motive := (HasBound _ _ _ _ _ · _)) (funext fun x => ?_) bound))
  · obtain ⟨B, m, k⟩ := ((isLow_pencils_band short s).sub (line.posPart.add (.of_mem (zero_mem _)))).sub ((Five.isLow_leg short.unit).1.smul j)
    exact ⟨B, ⟨m.1, m.2.1, m.2.2.imp fun _ k => ⟨k.1, k.2.mono (sub_le_sub_right (smul_le_smul_of_nonneg_left le k.1) _)⟩⟩, by rwa [Nat.cast_smul_eq_nsmul] at k⟩
  · exact ((IsConvex.add ((C.shortWing a).factors.pulls (Exact.pulls_place (-s) C.classes.outer.concave))
      (Divisors.sup_mem (Summit.Line.isConvex_snd (exp s)) (Summit.Line.isConvex_snd 0))).add ((C.shortWing a).grid.first.convex.const_mul j.cast_nonneg)).congr fun _ => by
        simp [core_apply, Layers.ends, units, placeClassProfile, posPart]; ring
  simp [core_apply, Layers.ends, units, spare, placeClassProfile, posPart, mul_max_of_nonneg _ _ e0.le]; ring

omit long short [C.HasGrids] in
theorem Pick.test_eq {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} (c : Pick w) {x} (one : c.k = [x]) (none : w.spare = []) (s : ℝ) :
    c.test s = Robustness.ExactTestTheory.exact d (C.classes.far.ζ x.2) C.classes.V (place s x.1.1) := by
  have m : x.1 ∈ w.l := c.eq ▸ List.mem_map_of_mem (one ▸ List.mem_singleton_self x)
  have e : C.classes.V ∘ (fun q => (place s x.1.1 q).1) = placeClassProfile w s := funext fun q => Near.band_eq_of_det_eq C.classes.outer ((w.factors.each _ m).2.2.2.1 q) _
  ext H N χ
  simp [Pick.test, one, spare, none, raw, Prime.exact, Fibres.points, lifts, Near.lifted, Robustness.ExactTestTheory.exact, ← e]; exact .inl rfl

end FormsAsCovers.Summit.Far.Short
