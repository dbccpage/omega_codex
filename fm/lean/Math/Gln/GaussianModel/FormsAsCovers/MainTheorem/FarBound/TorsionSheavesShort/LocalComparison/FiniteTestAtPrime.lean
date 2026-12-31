import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GoodPrimeHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory RamanujanBound Filter Topology Transport NumberField FormsAsCovers.Tests.Sheaves
open Grand (HasField)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Bound.Flat (Values)
open Fibres (polars polars_mem theories points Operator eventually_theories_of_rich unit_div)
open Period.Local (euler)
open Scales (plain Lies)
open Lift (partAlongDirection)

variable {P A R : Type} [Divisors P] {d : ℕ} [NeZero d] [Ring A] {F : Filtration (convex P) d A} [Ring R] [Algebra ℚ R] [BigLength R] {H : (convex P).Convex}
  {X : Summit.Model P d} {U V Z C W : P → ℝ} {Φ : Operator P} {a r : ℝ} {l : List (P → ℝ)} {κ : List (Exact.Class P × (P → ℝ))}

def ripeEulerChar (M : Cox.IsomorphismClass (F.axes H) R) : ℝ := euler (ob (partAlongDirection M.out))

theorem isTest_ripeEulerChar (Q) : (plain F R H).IsTest Q (cost d 1) ripeEulerChar := by
  have test : (plain F R H).IsTest (fun _ => True) 1 euler := Cox.isTest_chi ..
  refine ⟨fun _ _ _ e _ _ _ => test.1 (Cox.ext_ob_iff_isExt.2 (Scales.isExt_image_at_point e)) trivial trivial trivial, (Transport.cost_twist_constant_pos ..).le, fun {M} _ => (test.le (M := ob _) trivial).trans ?_⟩
  have mass (M) : (plain F R H).mass M = size (F.axes H).h (Cox.IsomorphismClass.out M) := (size_polar _).symm
  rw [one_mul, mass, mass, Summit.Hecke.size_out]
  exact Lift.size_along _ _ (A := F.rich H) .polar _

theorem hilbertOf_at_good_prime (E : (F.axes H).Mod R) : Summit.Near.hilbertOf H (T := plain F R H) ripeEulerChar (ob E) = (partAlongDirection E).obj.chi := funext fun g => by
  obtain ⟨e, -⟩ := Lift.sec_along (F.cox H) (γ := Exact.direction H) Exact.direction_nonneg 0 g E
  have twist : (plain F R H).twist g (ob E) = ob ((Shear.tw _ _ g).obj E) := Cox.twist_eq (K := F.cox H) (g := g)
  rw [Summit.Near.hilbertOf, twist, ripeEulerChar, Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨Functor.mapIso _ (Cox.outIso _) ≪≫ e⟩, Period.Local.euler_ob_eq_chi]
  simp [Axes.Large.chi]

theorem _root_.FormsAsCovers.Summit.Far.Prime.IsStrict.hilbert (h : Prime.IsStrict d U V Z κ l Φ) : ∀ᶠ T in theories P d, ∀ ⦃H a χ M⦄, T.Div = Deg H → T.IsTest (fun _ => True) a χ →
    T.LiesOn U M → Prime.exact d V κ l H (Summit.Near.hilbertOf H χ M) = T.op (points (κ.map (·.2) ++ l)) (Φ T χ) M := by
  have chow : points l * (κ.map fun x => .X (Exact.point V x.2)).prod - points (κ.map (·.2) ++ l) ∈ (whole P).null U := Tests.Space.toChow_eq.1 <| by
    simp only [points, List.map_append, List.prod_append, map_mul, map_list_prod, List.map_map]
    refine (mul_comm ..).trans (congrArg (List.prod · * _) (List.map_congr_left fun x i => ?_))
    have unit := h.unit _ (List.mem_append_left l (List.mem_map_of_mem i))
    exact Tests.Space.cls_congr (fun p q => by simp [Exact.point, h.lt x i p q]) (Exact.point_div (h.div (by simp)) unit) (unit_div unit)
  filter_upwards [h.lifts.2, h.lifts.1.bound, h.lifts.1.act, eventually_theories_of_rich (Tests.Space.eventually_null chow (h.div (by simp))), Fibres.eventually_theories.2 (.of_forall fun _ => id)]
    with T lift ⟨_, bound⟩ act null true H a χ M div test on
  obtain ⟨t, -, e⟩ := Fibres.exists_lifts (V := V) true div test.1 κ
  have sub {M} (m : T.LiesOn U M) : T.LiesOn Z M := m.mono fun p _ => h.le p
  have := null ((bound (test.mono (by simp))).mono fun _ => sub) on
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul] at this
  rw [← this, Prime.exact, LinearMap.comp_apply, LinearMap.comp_apply, e, ← true.const_eq]
  refine ((congrFun (Fibres.derive_eq div _ t M) 0).trans (congrArg _ (T.twist_zero _))).trans ((thick_liesOn Z).act_congr (fun M m => ?_) _ (sub on))
  refine .trans ?_ ((lift div test.1 (test.mono (by simp)) M m).trans (act (test.mono (by simp)) _ M m))
  rw [e]; exact congrArg t (T.twist_zero _).symm

omit [Divisors P] in
theorem points_scale {T : Sheaves P} {t} (test : T.IsTest (T.LiesOn Z) a t) (pos : 0 ≤ r) (div : ∀ υ ∈ l, υ ⊔ 0 ∈ T.Div) :
    ∀ M, T.LiesOn Z M → T.op (points (l.map (r • ·))) t M = (r ^ l.length • T.op (points l) t) M := by
  induction l with
  | nil => simp
  | cons υ l old =>
    obtain ⟨div, rest⟩ := List.forall_mem_cons.1 div
    have cons (υ : P → ℝ) (l) : points (υ :: l) = .X (υ ⊔ 0) * points l := rfl
    intro M on
    rw [List.map_cons, cons, cons, op_mul, op_mul, (thick_liesOn Z).op_congr (old rest) _ on, map_smul, Pi.smul_apply,
      show r • υ ⊔ 0 = r • (υ ⊔ 0) by ext; simp [mul_max_of_nonneg _ _ pos], (thick_liesOn Z).op_X_smul ((thick_liesOn Z).exists_op test _).choose_spec on div]
    exact (mul_assoc ..).symm

theorem div_plain : (plain F R H).Div = Deg H := Submodule.ext fun u => (F.cox H).mem_div.trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨u, m⟩, rfl⟩⟩

variable {b : Scales.Band P} {k : List (Scales.LinePolynomialData d b)}

variable (Z Φ l κ k) in
structure AreLifts : Prop where
  lifts : Fibres.Lifts b.V Z d κ Φ
  fibre : Z ∈ (whole P).Div ∧ 0 ≤ Z
  lines : (k.map (·.υ)).Perm (κ.map (·.2) ++ l)
  eq (H : (convex P).Convex) : Scales.global k H = Prime.exact d b.V κ l H

theorem AreLifts.strict (h : AreLifts Z Φ l κ k) : Prime.IsStrict d (Z ⊓ Scales.strict k 1) b.V Z κ l Φ :=
  have inner := Exact.div_of_concave (Scales.concave_strict k one_pos)
  ⟨h.lifts, Set.pair_subset (Tests.Space.inf_div h.fibre.1 inner) (Exact.div_of_concave b.concave), h.fibre.2,
    inf_le_left, fun _ m => let ⟨x, _, e⟩ := List.mem_map.1 (h.lines.mem_iff.2 m); e ▸ x.unit, fun x m p q => by
      obtain ⟨y, i, e⟩ := List.mem_map.1 (h.lines.mem_iff.2 (List.mem_append_left l (List.mem_map_of_mem m)))
      have : Scales.top k p < b.V p := by simpa [Scales.strict] using (lt_min_iff.1 q).2
      exact e ▸ ((Scales.le_top k p).2 y i).trans this.le⟩

theorem AreLifts.points_eq (h : AreLifts Z Φ l κ k) : points (k.map (·.υ)) = points (κ.map (·.2) ++ l) := by
  rw [points, points, (h.lines.map _).prod_eq]

theorem AreLifts.eq_of (h : AreLifts Z Φ l κ k) (concavity : IsConvex (-C)) (on : ∀ p, 0 < C p → b.z p = 0 ∧ C p ≤ b.V p) : ∀ᶠ T in theories P d, ∀ ⦃H a χ⦄ (v), T.Div = Deg H →
    T.IsTest (fun _ => True) a χ → T.Additive (T.LiesOn C) v → (∀ M, T.LiesOn C M → T.LiesOn (Scales.strict k 1) M → v M = Scales.global k H (Summit.Near.hilbertOf H χ M)) →
      (∀ M, T.LiesOn C M → T.LiesOn (Scales.top k) M → v M = 0) → ∀ M, T.LiesOn Z M → T.LiesOn C M → v M = T.op (points (k.map (·.υ))) (Φ T χ) M := by
  have := k.finite_toSet.fintype
  have dC := Exact.div_of_concave concavity
  have inner := Exact.div_of_concave (Scales.concave_strict k one_pos)
  have cover := Tests.Space.eventually_cover (Y := whole P) (fun j : Option {x | x ∈ k} => j.elim (Scales.strict k 1) (·.1.υ ⊔ 0)) (Tests.Space.inf_div h.fibre.1 dC)
    (Option.forall.2 ⟨inner, (unit_div ·.1.unit)⟩) 2 fun p q => by
      have le : (Z ⊓ C) p ≤ Scales.strict k 1 p + Scales.top k p := by simpa [Scales.strict] using .inr (on p (lt_min_iff.1 q).2).2
      obtain l | l := le_total (Scales.top k p) (Scales.strict k 1 p)
      · exact ⟨none, show _ ≤ 2 * Scales.strict k 1 p by linarith⟩
      obtain ⟨x, top⟩ := Scales.exists_top k (p := p) (by linarith)
      exact ⟨some x, show _ ≤ 2 * max (x.1.υ p) 0 by linarith [le_max_left (x.1.υ p) 0]⟩
  have null (x) (m : x ∈ k) : ∀ᶠ T in (whole P).rich, T.Null (Z ⊓ (x.υ ⊔ 0)) (points (k.map (·.υ))) := by
    have mem : x.υ ∈ k.map (·.υ) := List.mem_map_of_mem m
    have zero := Fibres.points_null mem x.unit
    exact zero (Z ⊓ (x.υ ⊔ 0)) (Tests.Space.inf_div h.fibre.1 (unit_div x.unit)) fun _ _ => min_le_right ..
  filter_upwards [h.strict.hilbert, h.lifts.1.bound, eventually_theories_of_rich cover, eventually_theories_of_rich (k.finite_toSet.eventually_all.2 null), eventually_theories_of_rich (Tests.Space.eventually_inf h.fibre.1 dC)]
    with T exact ⟨_, bound⟩ cover null both H a χ v div test add inside outside M z c
  replace bound := bound (test.mono (by simp))
  obtain ⟨_, t⟩ := (thick_liesOn Z).exists_op bound (points (k.map (·.υ)))
  have left {U W M} (m : T.LiesOn (U ⊓ W) M) : T.LiesOn U M := m.mono fun _ _ => min_le_left ..
  have right {U W M} (m : T.LiesOn (U ⊓ W) M) : T.LiesOn W M := m.mono fun _ _ => min_le_right ..
  refine sub_eq_zero.1 <| cover (fun M => v M - T.op (points (k.map (·.υ))) (Φ T χ) M) (fun _ _ _ e p q r => ?_) (fun j M m => sub_eq_zero.2 ?_) M (both M z c)
  · linear_combination add e (right p) (right q) (right r) - t.1 e (left p) (left q) (left r)
  obtain _ | ⟨y, i⟩ := j
  · rw [inside M (right (left m)) (right m), h.eq, h.points_eq]
    exact exact div test (m.mono fun p _ => min_le_min_right _ (min_le_left ..))
  exact (outside M (right (left m)) ((right m).mono fun p _ => max_le ((Scales.le_top k p).2 y i) (Scales.le_top k p).1)).trans
    (null y i (bound.mono fun _ => left) (m.mono fun p _ => min_le_min_right _ (min_le_left ..))).symm

variable (X) in
theorem AreLifts.value_eq (h : AreLifts Z Φ l κ k) (concavity on) : ∀ᶠ H in polars P, ∀ V : Values, (Scales.Point.finite (b := b) C concavity on).Works V.R X.self.all H k →
    ∀ E : (X.self.all.axes H).Mod V.R, Lies Z E → Lies C E →
      letI T := plain X.self.all V.R H; (Scales.Point.finite (b := b) C concavity on).value k E = T.op (points (k.map (·.υ))) (Φ T ripeEulerChar) (ob E) := by
  filter_upwards [polars_all (h.eq_of concavity on) X, Scales.eventually_part_mem concavity, polars_mem (Tests.Space.mem_div (Y := convex P) b.convex_z)] with H all mC mz V works E z c
  have glued := works.glued
  rw [Scales.Point.value]
  generalize Classical.epsilon ((Scales.Point.finite C concavity on).IsLocal (F := X.self.all) (H := H) (R := V.R) k) = t at glued
  change Scales.IsGlued k b.z b.V (Scales.strict k 1) (Scales.global k H) t at glued
  have sits {E : (X.self.all.axes H).Mod V.R} (l : Lies C E) : Scales.Sits b.z b.V (partAlongDirection E) := Lift.sits_ripe_of_off_of_lies (l.off mC mz (b.eq ▸ le_sup_right) (on · · |>.1)) (l.mono (on · · |>.2))
  have out {U M} (m : (plain X.self.all V.R H).LiesOn U M) : Lies U (Cox.IsomorphismClass.out M) := (congrArg ((plain X.self.all V.R H).LiesOn U) (Cox.isoClass_out M)).mpr m
  have key := all X.self V (fun M => t (partAlongDirection (Cox.IsomorphismClass.out M))) div_plain (isTest_ripeEulerChar _) (fun _ _ _ e p q r => glued.add (Scales.isExt_image_at_point e) (sits (out p)) (sits (out q)) (sits (out r)))
    (fun M p q => by rw [glued.inner (sits (out p)) (Lift.lies_ripe_of_lies (out q)), ← hilbertOf_at_good_prime, Cox.isoClass_out]) (fun M p q => glued.outer (sits (out p)) (Lift.lies_ripe_of_lies (out q))) (ob E) z c
  rw [← key]
  exact glued.add.iso (sits (out c)) (Functor.mapIso _ (Cox.outIso E))

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] [NeZero N] [Graph.IsGauss (Grand.Fld n)] {G : Tests.Hecke.Good n N} {pr : P → Graph.Pair n}

variable (d) in
def pointsCostConstant (m : ℕ) : ℝ := (Prime.dominatedPointCostConstant d / 2) ^ m * cost d 16 * cost d 1

theorem pointsCostConstant_pos (m) : 0 < pointsCostConstant d m := by have := Prime.dominatedPointCostConstant_pos (d := d); have := Transport.cost_twist_constant_pos d 1; have := Transport.cost_twist_constant_pos d 16; unfold pointsCostConstant; positivity

set_option maxHeartbeats 800000 in
theorem IsFaintPlusBounded.on {σ 𝒦 t} {D : ℕ → Lift.Support (X.self.all.rich H)} (h : IsFaintPlusBounded G pr X H Φ a W σ) (r0 : 0 < r) (unit : ∀ υ ∈ l, υ ∈ units P ∧ υ ⊔ 0 ∈ Deg H)
    (broad : ∀ i, IsConvex ((16 : ℝ) • (D i).h.1 - H.1) ∧ ∀ υ ∈ l, IsConvex ((D i).h.1 - (4 ^ i / r) • (υ ⊔ 0)))
    (on : ∀ i (V : Values) (E : (X.self.all.axes H).Mod V.R), (D i).Has E → Lies (Fibres.special pr G.v) E ∧ ((∀ y ∈ 𝒦, Grand.GradedComplexes.Kills y (𝟙 E.obj)) → Lies W E))
    (eq : ∀ (V : Values) (E : (X.self.all.axes H).Mod V.R), Lies (Fibres.special pr G.v) E → Lies C E →
      letI T := plain X.self.all V.R H; (t : ∀ V : Values, _ → ℝ) V E = T.op (points l) (Φ T ripeEulerChar) (ob E))
    (bound : ∃ b, AreTestsOfNorm X.self H (Fibres.special pr G.v) b fun _ => Φ _ ripeEulerChar) :
    AreNearFaintTestsOn G pr σ D 𝒦 C (fun i V E => (4 ^ i) ^ l.length * t V E) (r ^ l.length * (pointsCostConstant d l.length * a)) := by
  let θ (i : ℕ) : Tests.Poly P := ((4 ^ i) ^ l.length : ℝ) • points l
  have apply (T : Sheaves P) (i t M) : T.op (θ i) t M = (4 ^ i) ^ l.length * T.op (points l) t M := by simp only [θ, map_smul]; rfl
  have := Prime.dominatedPointCostConstant_pos (d := d); have := Transport.cost_twist_constant_pos d 16
  let c := r ^ l.length * ((Prime.dominatedPointCostConstant d / 2) ^ l.length * cost d 16)
  have norm (i) (V : Values) ⦃a t⦄ (test : (plain X.self.all V.R H).IsTest ((plain X.self.all V.R H).LiesOn (Fibres.special pr G.v)) a t) (E) (m : Lies (Fibres.special pr G.v) E) :
      |(plain X.self.all V.R H).op (θ i) t (ob E)| ≤ c * a * size (D i).h E := by
    have pos : (0 : ℝ) ≤ 4 ^ i / r := by positivity
    have le := (points_le (k := 1) (c := 16) (L := l.map ((4 ^ i / r) • ·)) (D i).ample (.of_nef H.2 (broad i).1)
      (List.forall_mem_map.2 fun υ m => ⟨(4 ^ i / r) • ⟨_, (unit υ m).2⟩, by ext; simp [mul_max_of_nonneg _ _ pos],
        .of_nef (show IsConvex ((4 ^ i / r) • (υ ⊔ 0)) from Divisors.smul_mem pos (Fibres.Finer.convex_pos (unit υ m).1)) ((broad i).2 υ m)⟩) test).2 E m
    rw [show ∀ L : List (P → ℝ), Summit.Hecke.points 1 L = points L by simp [Summit.Hecke.points, points],
      points_scale test pos (fun υ m => div_plain.ge (unit υ m).2) _ m, List.length_map, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)] at le
    rw [apply, abs_mul, abs_of_nonneg (by positivity), ← mul_div_cancel₀ (4 ^ i) r0.ne', mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by simp only [c]; ring)
  let R : ModelReadings X.self H (Fibres.special pr G.v) := ⟨D, 0, θ, c, fun i _ => (smul_zero (A := _ → ℝ) 2).symm ▸ (D i).isTest_zero, fun i V E h => (on i V E h).1,
    fun i V _ _ t => ⟨((thick_liesOn _).exists_op t _).choose_spec.1, (abs_of_nonneg (show 0 ≤ c by positivity)).symm ▸ norm i V t⟩⟩
  obtain ⟨⟨b, bound⟩, δ, s, _, -, small, faint, sum⟩ := And.intro bound (h X.self (χ := fun _ => ripeEulerChar) fun _ => isTest_ripeEulerChar _)
  refine ⟨fun i V E => (plain X.self.all V.R H).op (θ i) (Φ _ ripeEulerChar) (ob E), c * b, ⟨fun i V E => (plain X.self.all V.R H).op (θ i) (δ V) (ob E), fun i V E has kill => ?_,
    Eventually.mono (faint R) fun s h i => ?_⟩, fun i V => ⟨fun _ _ _ e x y z => (R.le i V (bound V)).1 (Cox.ext_ob_iff_isExt.2 e) (on i V _ x).1 (on i V _ y).1 (on i V _ z).1,
    fun E has => ⟨norm i V (bound V) E (on i V E has).1, fun m => (apply ..).trans (congrArg _ (eq V E (on i V E has).1 m).symm)⟩⟩⟩
  · dsimp only
    rw [((thick_liesOn _).and (thick_liesOn W)).op_congr (χ' := δ V + s V) (fun M m => sum V M m.1 m.2) _ ⟨(on i V E has).1, (on i V E has).2 kill⟩, map_add, Pi.add_apply, add_sub_cancel_left]
    exact (norm i V (small V) E (on i V E has).1).trans_eq (by simp only [c, pointsCostConstant]; ring)
  · replace h := h i
    rwa [show R.t s δ i = s • fun V E => (plain X.self.all V.R H).op (θ i) (δ V) (ob E) from funext₂ fun _ _ => zero_add _] at h

end FormsAsCovers.Summit.Far.Wild
