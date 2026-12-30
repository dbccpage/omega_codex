import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.ScaleBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.PolarisationChoice

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Main Fibres Joint
open Short (Rig Pick IsMiddle IsApt IsSlow Sequence cone_congr comes_congr comes_zero walls rounds)
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {u v y Ω : P → ℝ}
  (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) (s : ℝ)

structure IsLevel (u : P → ℝ) : Prop where
  comes : R.Comes u
  plain : Plain w s u
  factors : u.FactorsThrough w.σ

variable {R s}

namespace IsLevel

theorem add (a : IsLevel R s u) (b : IsLevel R s v) : IsLevel R s (u + v) := ⟨a.1.add b.1, a.2.add b.2, fun _ _ e => congrArg₂ (· + ·) (a.3 e) (b.3 e)⟩

theorem sup (a : IsLevel R s u) (b : IsLevel R s v) : IsLevel R s (u ⊔ v) := ⟨a.1.sup b.1, a.2.sup b.2, fun _ _ e => congrArg₂ max (a.3 e) (b.3 e)⟩

theorem smul (a : IsLevel R s u) {t : ℝ} (z : 0 ≤ t) : IsLevel R s (t • u) := ⟨a.1.smul z, a.2.smul z, fun _ _ e => congrArg (t * ·) (a.3 e)⟩

theorem zero : IsLevel R s 0 := ⟨comes_zero, .zero, fun _ _ _ => rfl⟩

theorem unit (f) : IsLevel R s fun p => (C.pr (w.σ p)).det.G f := ⟨R.unit f, .unit f, fun _ _ e => by simp only [e]⟩

theorem isLevel_neg_band : IsLevel R s (-placeClassProfile w s) := ⟨R.neg_band_mem_base w s, .band, fun _ _ e => by simp only [Joint.placeClassProfile, Pi.neg_apply, Function.comp_apply, e]⟩

theorem fast : IsLevel R s (C.fast ∘ w.σ) :=
  have anomaly : IsLevel R s (-fun q => (C.pr (w.σ q)).det.anomaly 2) := Eq.subst (funext fun q => map_neg (C.pr (w.σ q)).det.G _) (unit _)
  Eq.subst (funext fun _ => by simp [Choices.fast, Grand.Chain.z, div_eq_inv_mul, mul_max_of_nonneg _ _ (show 0 ≤ (Real.log 2)⁻¹ by positivity)])
    ((anomaly.smul (t := (Real.log 2)⁻¹) (by positivity)).sup zero)

theorem mem (a : IsLevel R s u) (z : 0 ≤ u) : u ∈ R.map.base.cone := R.mem_cone.2 ⟨a.1, z⟩

end IsLevel

theorem eq_of_basic {Q : Type} [Divisors Q] {k} {c : Q → Grand.Chain k} {υ u p q} (h : Infinity.True.IsBasic c υ u) (e : c p = c q) (f : υ p = υ q) : u p = u q := by
  induction h with
  | @limit u v _ near ih =>
    refine eq_of_abs_sub_nonpos (Infinity.Norm.Setup.le_of_eps (f := fun ε => ε * Divisors.majorant p + ε * Divisors.majorant q) fun ε pos => ?_)
    grw [← near ε pos p, ← near ε pos q, ih ε pos, abs_sub_comm (u q)]; exact abs_sub_le ..
  | _ => simp_all

theorem units_mid (middle : IsMiddle w mid) {υ} (m : υ ∈ units w s (spare w s)) (q) : υ (mid q) = 0 := by
  obtain m | m := List.mem_append.1 m <;> obtain ⟨x, i, rfl⟩ := List.mem_map.1 m
  exacts [by simp [middle.factor x i], by simp [middle.spare x i]]

theorem sum_comp (l : List (P → ℝ)) : l.sum ∘ mid = (l.map (· ∘ mid)).sum := map_list_sum (LinearMap.funLeft ℝ ℝ mid) l

theorem isLevel_walls (serves : R.Serves w) (middle : IsMiddle w mid) : IsLevel R s ((walls w s).sum ∘ mid) := by
  rw [sum_comp]
  refine List.sum_induction _ (fun _ _ => .add) .zero (List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => ?_,
    List.forall_mem_map.2 fun υ m => Eq.subst (funext fun q => by simp [units_mid middle m]) IsLevel.zero⟩))
  have det := (w.factors.each x m).2.2.2.1
  refine ⟨comes_congr (serves.comes_wall m (-s) 0) (funext fun q => by simp [place, middle.factor x m]), (Plain.wall 0 m).congr fun q => by simp [place, Exact.thin, middle.factor x m],
    fun p q e => eq_of_basic (u := C.classes.far.Z) (p := place s x.1 (mid p)) (q := place s x.1 (mid q)) C.classes.far.base.basic ?_ (by simp [place, middle.factor x m])⟩
  change (Exact.scale (-s) (C.pr (x.1 (mid p)).1)).det = (Exact.scale (-s) (C.pr (x.1 (mid q)).1)).det
  rw [Exact.scale_det, Exact.scale_det, det, det, middle.base, middle.base, e]

theorem tips_mem {S : Type} [SetLike S (P → ℝ)] [AddSubmonoidClass S (P → ℝ)] {A : S} (h : ∀ υ ∈ units w s (spare w s), υ⁺ ∈ A ∧ (-υ)⁺ ∈ A) : tips w s ∈ A :=
  add_mem (list_sum_mem (List.forall_mem_map.2 (h · · |>.1))) (list_sum_mem (List.forall_mem_map.2 (List.forall_mem_map.2 (h · · |>.2))))

theorem mem_units (serves : R.Serves w) {υ} : υ ∈ units w s (spare w s) ↔ ∃ i, exp s • R.along.υ i = υ := by
  rw [show units w s (spare w s) = (w.l.map (fun x p => (x.1 p).2) ++ w.spare).map (exp s • ·) by rw [List.map_append, List.map_map]; rfl, List.mem_map]
  simp only [serves.lines, exists_exists_eq_and]

def cap (y Ω : P → ℝ) : P → ℝ := Ω⁺ + (y⁺ + -Ω) + (y⁺ + -Ω)

theorem cap_mem (a : R.Comes y) (b : R.Comes (-Ω)) (le : Ω ≤ y) : cap y Ω ∈ R.map.base.cone ∧ (convex P).Dominates (cap y Ω) Ω⁺ ∧ cap y Ω - Ω⁺ ∈ R.map.base.cone :=
  have part : R.Comes (Ω⁺ + -Ω) := comes_congr (comes_zero.sup b) (by rw [posPart_def, sup_add, add_neg_cancel, zero_add])
  have top : R.Comes y⁺ := a.sup comes_zero
  have half := R.mem_cone.2 ⟨top.add b, sub_nonneg.2 (le.trans (le_posPart y))⟩
  have less : cap y Ω - Ω⁺ ∈ R.map.base.cone := cone_congr (add_mem half half) (by unfold cap; module)
  ⟨R.mem_cone.2 ⟨comes_congr ((part.add top).add (top.add b)) (by unfold cap; module), (posPart_nonneg Ω).trans (sub_nonneg.1 (R.mem_cone.1 less).2)⟩,
    ⟨(comes_congr ((part.add part).add (top.add top)) (by unfold cap; module)).convex, R.map.base.convex less⟩, less⟩

variable (R) in
structure AreGiven (B v D : P → ℝ) : Prop where
  mem : D ∈ R.map.base.cone ∧ D ∘ Short.middle R.along.toProduct ∈ R.map.base.cone
  dom ⦃H : (convex P).Convex⦄ : B ∈ Deg H → Global.tips R.along.toProduct ∈ Deg H → v ∈ Deg H → D ∈ Deg H ∧ D ∘ Short.middle R.along.toProduct ∈ Deg H

structure IsFirst (f : Line.Product ι X₀ X) (U : P → ℝ) (H : (convex P).Convex) : Prop where
  slow : ∃ A, IsSlow (Short.middle f) U A 1 4⁻¹ H
  least : H.1 ∘ Short.middle f ≤ H
  stable : Global.IsStable f H

theorem IsFirst.large {f : Line.Product ι X₀ X} {U H} (h : IsFirst f U H) : Diagonal.IsLarge H.1 :=
  let ⟨_, s⟩ := h.slow; ⟨_, s.small.1, (le_add_of_nonneg_right fun _ => (majorant_pos _).le).trans s.large⟩

structure Weighs {f : Line.Product ι X₀ X} {β : Scales.Band P} {k : List (Scales.LinePolynomialData d β)} (W : Global.Walls f k) (t : ℝ) (H : (convex P).Convex) : Prop where
  one : 1 ≤ t
  round : IsConvex (t • H.1 - (2 : ℝ) • (β.U + W.S + W.U.1))
  le : (2 : ℝ) • W.S ≤ t • H.1

variable (R) in
structure Chosen {β : Scales.Band P} {k : List (Scales.LinePolynomialData d β)} (W : Global.Walls R.along.toProduct k) (B D₀ Ω : P → ℝ) (r : ℕ) (γ t : ℝ) (H : (convex P).Convex) (Z D b : P → ℝ) :
    Prop where
  affords {H₀} (g : Line.Levels R.along.lines H₀ H) : g.h.1 = (8⁻¹ : ℝ) • H.1 - (8 * t)⁻¹ • W.S → W.Affords r (γ⁻¹ • Z) D (8 * t) g
  extra : D ∈ R.map.base.cone ∧ ∃ c ∈ Set.Ioc (0 : ℝ) 1, D = c • D₀
  long : b - (B + β.z) ∈ R.map.base.cone
  walls : b - (Fintype.card ι : ℝ) • β.Z ∘ Short.middle R.along.toProduct ∈ R.map.base.cone
  above : ∃ A, ∃ c > (0 : ℝ), (convex P).Dominates A (c • Ω⁺) ∧ A ∈ R.map.base.cone ∧ Z - (β.Z + γ • Global.tips R.along.toProduct + b + D + A) ∈ R.map.base.cone

set_option maxHeartbeats 800000 in
theorem affords {f : Line.Product ι X₀ X} [f.IsPerfect] {β : Scales.Band P} {k : List (Scales.LinePolynomialData d β)} {W : Global.Walls f k} {H₀ H} {g : Line.Levels f.lines H₀ H} {Z D : P → ℝ} {r : ℕ}
    {t n γ : ℝ} (eq : g.h.1 = (8⁻¹ : ℝ) • H.1 - (8 * t)⁻¹ • W.S) (one : γ ∈ Set.Icc 1 t) (stable : Global.IsStable f H) (large : Diagonal.IsLarge H.1) (mem : Z ∈ Deg H ∧ 0 ≤ Z)
    (extra : IsConvex D ∧ 0 ≤ D ∧ D ≤ D ∘ Global.middle f + Global.tips f) (flat : W.U.1 ∘ Global.middle f = W.U) (less : IsConvex (n • β.Z - W.Z)) (cZ : IsConvex Z)
    (key : IsConvex (t • H.1 - (2 : ℝ) • (β.U + W.S + W.U.1))) (twice : IsConvex ((2 : ℝ) • H.1 - H.1 ∘ Global.middle f)) (first : IsConvex (Z - (β.Z + (r : ℝ) • β.z)))
    (second : IsConvex (Z - (γ • Global.tips f + n • (β.Z + β.Z ∘ Global.middle f) + γ • (D + D ∘ Global.middle f)))) : W.Affords r (γ⁻¹ • Z) D (8 * t) g := by
  have γ0 := one_pos.trans_le one.1; have t0 := γ0.trans_le one.2; have inv := (inv_pos.2 γ0).le; have mid {u} (c : IsConvex u) := Global.convex_middle f c
  have round := key.add ((β.convex.1.add W.U.2).const_mul zero_le_two)
  have wall := less.add (W.nef.2.const_mul (sub_nonneg.2 (div_le_one_of_le₀ (show γ ≤ 8 * t by linarith [one.2]) (by positivity))))
  refine ⟨stable, large, ⟨Submodule.smul_mem _ _ mem.1, smul_nonneg inv mem.2⟩, extra, (mid (key.add ((β.convex.1.add W.nef.1).add β.convex.1))).congr fun p => ?_,
    ⟨((key.add (((β.convex.1.add W.nef.1).add W.U.2).add W.U.2)).add (IsConvex.const_mul (c := 7 * t) H.2 (by positivity))).congr fun _ => ?_,
      (first.add (cZ.const_mul (c := 8 * t / γ - 1) (sub_nonneg.2 ((one_le_div γ0).2 (by linarith [one.2]))))).congr fun _ => ?_⟩,
    ((((round.add (mid (round.add (W.nef.1.const_mul zero_le_four)))).const_mul (c := (16 * t)⁻¹) (by positivity)).add ((twice.add H.2).const_mul (c := 5 / 16) (by positivity)))).congr fun _ => ?_,
    ((second.add (wall.add (mid wall))).const_mul inv).congr fun _ => ?_⟩
  · rw [eq]; dsimp; rw [show W.U.1 (Global.middle f p) = _ from congrFun flat p]; field_simp; ring
  · dsimp; ring
  · dsimp; field_simp; ring
  · rw [eq]; dsimp; field_simp; ring
  dsimp; field_simp; ring

theorem exists_least {f : Line.Product ι X₀ X} {U A M ϰ H} (h : IsSlow (Short.middle f) U A M ϰ H) :
    ∃ c ≥ (0 : ℝ), ∃ A H', IsSlow (Short.middle f) U A M ϰ H' ∧ H'.1 ∘ Short.middle f ≤ H' ∧ H'.1 = H.1 + c • Global.tips f := by
  obtain ⟨c, c0, near⟩ := ((eventually_ge_atTop 0).and (Global.eventually_near f H.2)).exists
  have cv := (Global.convex_tips f).const_mul c0; have up (p) := mul_nonneg c0 (Global.tips_nonneg f p)
  have zero (p) : Global.tips f (Short.middle f p) = 0 := by simp [Global.tips, f.υ_pair]
  exact ⟨c, c0, A + c • Global.tips f, ⟨_, IsConvex.add H.2 cv⟩, ⟨h.small, h.large.trans (smul_le_smul_of_nonneg_left (fun p => le_add_of_nonneg_right (up p)) h.small.1.le),
    add_le_add h.le le_rfl, (h.above.add cv).congr fun _ => by dsimp; ring, ((h.middle.add cv).add cv).congr fun _ => by dsimp; rw [zero]; ring,
    (h.killer.add (cv.const_mul (inv_nonneg.2 M.cast_nonneg))).congr fun _ => by dsimp; rw [zero]; ring, fun p => by have := h.twice p; dsimp at this ⊢; rw [zero]; linarith [up p]⟩,
    fun p => by dsimp; rw [zero]; linarith [neg_le_of_abs_le (near p)], rfl⟩

theorem exists_firsts (f : Line.Product ι X₀ X) [f.IsPerfect] (inscribes : X.NearlyContainsPolytopes) {U : ℕ → P → ℝ} (cU : ∀ t, IsConvex (U t)) {p : ℕ → _ → Prop} (h : ∀ t, ∀ᶠ H in polars P, p t H) :
    letI mid := Short.middle f; ∃ L : (convex P).Convex, ∀ t, ∃ H A, ∃ τ ≥ (0 : ℝ), p t H ∧ IsSlow mid (U t) A 1 4⁻¹ H ∧ H.1 ∘ mid ≤ H ∧ Global.IsStable f H ∧
      IsConvex ((2 : ℝ) • (U t + U t ∘ mid) + (6 : ℝ) • (majorant + majorant ∘ mid) + (t + 1 : ℝ)⁻¹ • L.1 + τ • Global.tips f - H.1) := by
  have cm : IsConvex (majorant (P := P)) := Divisors.majorant_mem; have mid {u} (c : IsConvex u) := Global.convex_middle f c
  have dom {u} (c : IsConvex u) : ∀ᶠ H in polars P, u ∈ Deg H := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  refine ((Global.frequently_stable f).and_eventually (((dom cm).and ((dom (mid cm)).and (dom (Global.convex_tips f)))).and (eventually_countable_forall.2 fun t =>
    (dom (exists_polar (h t)).choose_spec.1).and (dom ((cU t).add (mid (cU t))))))).exists.imp fun L ⟨stable, ⟨d₁, d₂, ends⟩, each⟩ t => ?_
  obtain ⟨_, -, slow⟩ := Short.exists_slow inscribes (mid := Short.middle f) (fun _ => mid) (fun _ => congrArg (f.pair · 0) (f.fst_pair ..)) (cU t) one_pos
  obtain ⟨L', ⟨k, eL⟩, slow⟩ := slow L
  have same : L'.1 ∈ Deg L := eL ▸ add_mem (add_mem ((convex P).polar L).2 (Submodule.smul_mem _ _ d₁)) (add_mem stable.middle (Submodule.smul_mem _ _ d₂))
  obtain ⟨T, (T0 : 0 < T), -, (less : IsConvex (T • L.1 - L'.1))⟩ := ((eventually_gt_atTop 0).and ((Transport.IsAmple.polar (A := X.self.all.rich L)).eventually ⟨_, same⟩)).exists
  obtain ⟨H₁, slow, dH, bound⟩ := slow ((t + 1) * T)⁻¹ (by positivity)
  obtain ⟨τ, τ0, A, H, slow, least, eH⟩ := exists_least slow
  replace dH : L.1 ∈ Deg H := deg_le (Global.mem_deg H₁.2 ((convex P).polar H).2 (((Global.convex_tips f).const_mul τ0).congr (congrFun (eq_sub_of_add_eq' eH.symm)))) dH
  have large : Diagonal.IsLarge H.1 := ⟨_, slow.small.1, (le_add_of_nonneg_right fun _ => (majorant_pos _).le).trans slow.large⟩
  exact ⟨H, A, τ, τ0, (exists_polar (h t)).choose_spec.2 H (deg_le dH (each t).1), by simpa using slow, least, stable.alike (large.isBig H.2 le_rfl) dH (eH ▸ add_mem (Global.mem_deg H₁.2
    (add_mem (add_mem (Submodule.smul_mem _ _ (each t).2) (Submodule.smul_mem _ _ (add_mem d₁ d₂))) (Submodule.smul_mem _ _ same)) bound) (Submodule.smul_mem _ _ ends)),
    (bound.add (less.const_mul (c := ((t + 1) * T)⁻¹) (by positivity))).congr fun _ => by rw [eH]; dsimp; push_cast; field_simp; ring⟩

theorem isConvex_sub_walls_and_tips (sound : IsSound w) (serves : R.Serves w) (card : w.spare.length + w.l.length = Fintype.card ι) {S : Summit.Boundary.Scale X} (heavy : IsSaturatedBaseScale w s S) :
    IsConvex ((2 * Fintype.card ι : ℝ) • S.B.1 - (walls w s).sum) ∧ IsConvex ((2 * Fintype.card ι : ℝ) • S.B.1 - exp s • Global.tips R.along.toProduct) := by
  refine ⟨Short.convex_above S.B.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 (heavy.factor · · |>.2), List.forall_mem_map.2 heavy.line⟩)
    (mod_cast by simp [walls, Joint.units, spare]; omega), ?_⟩
  have each (i) : IsConvex ((2 : ℝ) • S.B.1 - exp s • |R.along.υ i|) := by
    refine (((heavy.line _ ((mem_units serves).2 ⟨i, rfl⟩)).const_mul zero_le_two).add ((R.lines i).1 (exp s)).convex).congr fun q => ?_
    change 2 * (S.B.1 q - max (exp s * R.along.υ i q) 0) + exp s * R.along.υ i q = 2 * S.B.1 q - exp s * |R.along.υ i q|
    rw [show exp s * |R.along.υ i q| = |exp s * R.along.υ i q| by rw [abs_mul, Real.abs_exp]]
    generalize exp s * R.along.υ i q = a, S.B.1 q = b; clear * -; grind
  exact IsConvex.congr ((convex P).Convex.sum_mem (t := .univ) fun i _ => each i) fun _ => by simp [Global.tips, Finset.mul_sum]; ring

end FormsAsCovers.Summit.Far.Long
