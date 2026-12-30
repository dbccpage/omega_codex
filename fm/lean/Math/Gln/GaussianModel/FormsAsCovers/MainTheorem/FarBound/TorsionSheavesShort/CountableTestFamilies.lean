import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Boundary

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s : ℝ}
  {mid : P → P} {u : P → ℝ}

theorem convex_sum {l : List (P → ℝ)} (h : ∀ u ∈ l, IsConvex u) : IsConvex l.sum := list_sum_mem (S := (convex P).Convex) h

theorem convex_rest {l : List (P → ℝ)} (h : ∀ u ∈ l, IsConvex u) {u} (m : u ∈ l) : IsConvex (l.sum - u) := by
  classical
  rw [← List.sum_erase m, add_sub_cancel_left]; exact convex_sum fun v k => h v (List.mem_of_mem_erase k)

theorem convex_above {l : List (P → ℝ)} {U : P → ℝ} {t : ℝ} (c : IsConvex U) (h : ∀ u ∈ l, IsConvex (U - u)) (le : l.length ≤ t) : IsConvex (t • U - l.sum) := by
  induction l generalizing t with
  | nil => simpa using! Divisors.smul_mem (by simpa using le : 0 ≤ t) c
  | cons u l old =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 h
    exact (a.add (old (t := t - 1) b (le_sub_iff_add_le.2 (by simpa using le)))).congr fun _ => by simp; ring

theorem le_ends {l : List (P → ℝ)} (q) : 0 ≤ ends l q ∧ ∀ υ ∈ l, υ q ≤ ends l q :=
  have pos : ∀ u ∈ l.map (·⁺), 0 ≤ u := List.forall_mem_map.2 fun _ _ => posPart_nonneg _
  ⟨List.sum_nonneg pos q, fun υ m => ((le_posPart υ).trans (List.single_le_sum pos _ (List.mem_map_of_mem m))) q⟩

theorem base_unit (sound : IsSound w) (s g) : letI u := (fun q => (C.T.moved C.k q).det.G g) ∘ foot w s; u ∈ Grand.Limit.units P ∧ X.IsLow (pencils w) u := by
  obtain ⟨φ, h⟩ := FormsAsCovers.Blur.Periods.exists_val g
  obtain ⟨ψ, k⟩ := Five.exists_moved (G := G) (-s) φ
  have e : (fun q => (C.T.moved C.k q).det.G g) ∘ foot w s = fun p => (C.pr (w.σ p)).det.val ψ := funext fun p => (h _).symm.trans (k (C.pr (w.σ p)))
  rw [e]; exact ⟨w.factors.family.dets.unit ψ.val, sound.unit ψ.val⟩

omit [NeZero d] in
theorem eventually_dominates (S : Scale X) (m : u ∈ Deg S.H) : ∀ᶠ R : ℝ in atTop, (convex P).Dominates (R • S.U.1) u :=
  have am : Transport.IsAmple (X.self.all.rich S.H) (⟨S.U.1, S.deg⟩ : Deg S.H) := S.ample
  (am.eventually ⟨u, m⟩).mono fun _ k => ⟨k.1, k.2⟩

omit [NeZero d] in
theorem scales_convex {Z} (c : IsConvex u) : ∀ᶠ S in scales X Z, u ∈ Deg S.H := scales_deg (Tests.Space.mem_div (Y := convex P) c)

instance : Countable (Pick w) := Function.Injective.countable (f := fun c : Pick w => c.k.map Prod.snd) <| by
  rintro ⟨k, e⟩ ⟨k', e'⟩ h
  obtain rfl : k = k' := (List.zip_of_prod e h).trans (List.zip_of_prod e' rfl).symm
  rfl

variable (w) in
def count : ℕ := 2 * w.l.length + w.spare.length + 1

variable (w s) in
def rounds : List (P → ℝ) := w.l.map (C.classes.far.H ∘ place s ·.1) ++ w.l.map fun x q => C.classes.far.H ((place s x.1 q).1, 0)

omit [NeZero d] in
theorem unit_of_mem : ∀ υ ∈ units w s (spare w s), υ ∈ Grand.Limit.units P := List.forall_mem_append.2
  ⟨List.forall_mem_map.2 fun x m => Submodule.smul_mem _ _ (w.factors.each x m).2.1, List.forall_mem_map.2 fun υ m => Submodule.smul_mem _ _ (w.factors.unit υ m)⟩

omit [NeZero d] in
variable (w s) in
theorem convex_rounds : ∀ u ∈ rounds w s, IsConvex u := List.forall_mem_append.2
  ⟨List.forall_mem_map.2 fun x m => (Basic.pulls w s m).line (Submodule.smul_mem _ (exp s) (w.factors.each x m).2.1) C.classes.far.convex,
    List.forall_mem_map.2 fun _ m => (Basic.pulls w s m).line (zero_mem _) C.classes.far.convex⟩

theorem convex_walls (sound : IsSound w) (s) : ∀ u ∈ walls w s, IsConvex u := List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => (sound.wall s x m).1.1,
  List.forall_mem_map.2 fun υ m => Divisors.sup_mem (Divisors.unit_mem (unit_of_mem υ m)) IsConvex.zero⟩

theorem low_walls (sound : IsSound w) (s) : X.IsLow (pencils w) (walls w s).sum := List.sum_induction _ (fun _ _ => .add) (.of_mem (zero_mem _)) <|
  List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => .of_mem (sound.wall s x m).1, List.forall_mem_map.2 fun υ m => (sound.line s υ m).posPart⟩

theorem isLow_pencils_band (sound : IsSound w) (s) : X.IsLow (pencils w) (placeClassProfile w s) := neg_neg (placeClassProfile w s) ▸ (sound.base s C.classes.outer.base C.classes.outer.concave).neg

theorem exists_weight_bound₂ (sound : IsSound w) (s) : ∃ U, IsConvex U ∧ ∃ B ∈ X.lows (pencils w), ∀ ⦃S : Scale X⦄, S.l.IsCountablyGenerated → S.B.1 ∈ X.lows (pencils w) →
    IsConvex (S.U.1 - U) → IsConvex (S.B.1 - B) → IsSaturatedBaseScale w s S := by
  refine ⟨_, convex_sum (convex_rounds w s), (low_walls sound s).dominated.imp fun B => .imp_right fun dom S count low x y => ?_⟩
  have round {u} (m : u ∈ rounds w s) : IsConvex (exp (s ^ 2) • S.U.1 - u) :=
    ((x.add (convex_rest (convex_rounds w s) m)).add (IsConvex.const_mul S.U.2 (sub_nonneg.2 (Real.one_le_exp (sq_nonneg s))))).congr fun _ => by dsimp; ring
  have wall {u} (m : u ∈ walls w s) : IsConvex (S.B.1 - u) := ((y.add dom.2).add (convex_rest (convex_walls sound s) m)).congr fun _ => by dsimp; ring
  exact ⟨count, low, fun _ m => ⟨round (List.mem_append_left _ (List.mem_map_of_mem m)), wall (List.mem_append_left _ (List.mem_map_of_mem m))⟩,
    fun _ m => wall (List.mem_append_right _ (List.mem_map_of_mem m)), fun _ m => round (List.mem_append_right _ (List.mem_map_of_mem m))⟩

namespace Rig
variable (ρ : Rig w s) (c : Pick w)

theorem length_le : (ρ.lineTestList c).length ≤ count w := by
  have := (List.length_map _).symm.trans (congrArg List.length c.eq)
  simp [lineTestList, count, spare]; omega

variable {c} in
theorem mem_units {x} (m : x ∈ ρ.lineTestList c) : x.υ ∈ units w s (spare w s) := by
  obtain m | m := List.mem_append.1 m <;> obtain ⟨y, k, rfl⟩ := List.mem_pmap.1 m
  exacts [List.mem_append_right _ k, List.mem_append_left _ (List.mem_map.2 ⟨y.1, c.eq ▸ List.mem_map_of_mem k, rfl⟩)]

theorem test_eq (sound : IsSound w) (S : Scale X) :
    test w s (raw s c.k) (spare w s) S = fun i => S.fits.family.N i ^ (ρ.lineTestList c).length • Scales.global (ρ.lineTestList c) (S.fits.family.H i) := by
  obtain ⟨B, h⟩ := sound.eventually_factor.exists
  obtain ⟨k, e, -⟩ := h s c.k c.eq
  rw [← e, ← Five.exact_eq_test S.fits]
  refine Scales.exact_eq S.fits.family (.trans ?_ (congrArg _ ((congrArg (List.map fun x => x.1.poly (Exact.point (placeClassProfile w s) x.2)) e.symm).trans List.map_map)))
  simp only [Rig.lineTestList, List.map_append, List.map_pmap, Scales.Source.Serves.theta_eq_poly_point, Scales.spare, List.pmap_eq_map, raw, List.map_map, (ρ.same _).1, ρ.eq.2.1]; rfl

theorem under {S : Scale X} (heavy : IsSaturatedBaseScale w s S) : IsConvex ((count w : ℝ) • S.B.1 - ρ.b.Z) := ρ.base ▸
  convex_above S.B.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => (heavy.factor x m).2, List.forall_mem_map.2 heavy.line⟩)
    (Nat.cast_le.2 (by simp [walls, units, spare, count]; omega))

variable (mid) in
def Fits (A : ℝ) (S : Scale X) : Prop := ∃ t : ℝ, IsConvex (S.U.1 + t • S.B.1 - A • (ρ.b.U + ρ.b.U ∘ mid))

end Rig

variable (w s mid) in
def OnPoints (U : P → ℝ) (A : ℝ) (D : Set (P → ℝ)) (a : ℝ) : Prop := ∀ (ρ : Rig w s) (c : Pick w) ⦃x⦄, ρ.IsTrue x →
  ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → S.fits.family.Small (fun _ => D) → ρ.Fits mid A S →
    ∀ W ∈ S.base, W⁺ ≤ (x.core ⊓ x.inner (ρ.lineTestList c))⁺ → S.fits.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s) S) (fun _ => D) W (A * (a + error (ρ.lineTestList c).length x))

set_option maxHeartbeats 800000 in
theorem exists_rig (sound : IsSound w) : ∃ B ≥ 1, ∀ s, ∃ L : (convex P).Convex, ∀ R ≥ (1 : ℝ), ∀ ν > (0 : ℝ), ∃ ρ : Rig w s, ρ.b.B = R ^ (frank G.n - 1 + 1) * B ∧
    ρ.b.U = R⁻¹ • (rounds w s).sum + ((walls w s).sum + C.fast ∘ w.σ) + ν • L.1 := by
  have dom := C.classes.far.dominates _ (.inl rfl)
  obtain ⟨B, one, fare, all⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop (Scales.pointNorm d)).and <| eventually_all.2 fun a =>
    Scales.exists_source (d := d) (graph := graph C) (Tests.Space.mem_div (Y := convex _) (FormsAsCovers.Near.Copy.convex_z ⟨C.classes.family.chains.2, C.classes.family.chains.3⟩)) (C.classes.far.valid a) C.classes.outer.concave ⟨C.classes.far.convex, dom.convex⟩
      ((C.classes.far.exact a).lower sound.costs) ((C.classes.far.deep a).lower sound.costs) ((C.classes.far.lean a).lower sound.costs) ((C.classes.graphs a).lower sound.costs)).exists
  choose source same using all
  refine ⟨B, one, fun s => ?_⟩
  have own (x) (m : x ∈ w.l) := Submodule.smul_mem _ (exp s) (w.factors.each x m).2.1
  refine (w.l.finite_toSet.eventually_all.2 fun x m => (source true).eventually_walls (Basic.pulls w s m) (own x m)).exists.imp fun L fat R R1 ν ν0 => ?_
  have R0 : 0 < R := by linarith
  have cw := convex_walls sound s; have cr := convex_rounds w s
  have cz : IsConvex (C.fast ∘ w.σ) := w.grid.first.convex
  have first := (convex_sum cr).const_mul (inv_pos.2 R0).le
  have last := IsConvex.const_mul L.2 ν0.le
  have large : B ≤ R ^ (frank G.n - 1 + 1) * B := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  have low : X.IsLow (pencils w) fun p => (C.pr (w.σ p)).det.anomaly 2 := sound.unit _
  have anomaly : (fun p => (C.pr (w.σ p)).det.anomaly 2) ∈ Grand.Limit.units P := w.factors.family.dets.unit _
  have wall {x} (m : x ∈ w.l) : IsConvex ((walls w s).sum - C.classes.far.Z ∘ place s x.1) := convex_rest cw (List.mem_append_left _ (List.mem_map_of_mem m))
  have line {υ} (m : υ ∈ units w s (spare w s)) : IsConvex ((walls w s).sum - υ ⊔ 0) := convex_rest cw (List.mem_append_right _ (List.mem_map_of_mem m))
  obtain ⟨U, eU⟩ : ∃ U, U = R⁻¹ • (rounds w s).sum + ((walls w s).sum + C.fast ∘ w.σ) + ν • L.1 := ⟨_, rfl⟩
  have above : IsConvex (U - (walls w s).sum) ∧ IsConvex (U - C.fast ∘ w.σ) :=
    ⟨((first.add cz).add last).congr fun _ => by rw [eU]; dsimp; ring, ((first.add (convex_sum cw)).add last).congr fun _ => by rw [eU]; dsimp; ring⟩
  have round {u} (m : u ∈ rounds w s) : IsConvex (R • U - u - (walls w s).sum) :=
    (((convex_rest cr m).add ((convex_sum cw).const_mul (sub_nonneg.2 R1))).add ((cz.add last).const_mul R0.le)).congr fun _ => by rw [eU]; dsimp; field_simp; ring
  refine ⟨⟨⟨(Real.log 2)⁻¹ • -fun p => (C.pr (w.σ p)).det.anomaly 2, C.fast ∘ w.σ, placeClassProfile w s, U, (walls w s).sum, graph C ∘ foot w s, _, le_trans one large,
    Submodule.smul_mem _ _ (neg_mem anomaly), funext fun p => ?_, w.factors.pulls (Exact.pulls_place _ C.classes.outer.concave),
    (above.2.add cz).congr fun _ => sub_add_cancel .., convex_sum cw⟩, B, R, source, same, fun x m a => ?_, ⟨rfl, rfl, rfl⟩, low.neg.smul _, fare.trans large,
    fun υ m => ⟨unit_of_mem υ (List.mem_append_right _ m), line (List.mem_append_right _ m)⟩, rfl, above,
    fun x m => ((round (List.mem_append_right _ (List.mem_map_of_mem m))).add (convex_sum cw)).congr fun _ => sub_add_cancel .., fun x m c => ?_⟩, rfl, eU⟩
  · simp [Choices.fast, Grand.Chain.z, div_eq_inv_mul, mul_max_of_nonneg _ _ (show 0 ≤ (Real.log 2)⁻¹ by positivity)]
  · have det := (w.factors.each x m).2.2.2.1
    refine ⟨Basic.pulls w s m, own x m, funext fun q => (Exact.scale_z.trans ((Infinity.Pole.legs_det (C.pr (x.1 q).1)).1.symm.trans (congrArg Grand.Chain.z (det q)))).symm,
      funext fun q => (Near.band_eq_of_det_eq C.classes.outer (det q) _).symm, funext fun q => congrArg (Exact.graphOf _) ?_, by linarith, le_rfl, ?_, ?_,
      line (List.mem_append_left _ (List.mem_map_of_mem m))⟩
    · change (Exact.scale (-s) (C.pr (w.σ q))).det = (Exact.scale (-s) (C.pr (x.1 q).1)).det
      rw [Exact.scale_det, Exact.scale_det, det]
    · rw [(same a).2.1, (same a).2.2]
      exact ((round (List.mem_append_left _ (List.mem_map_of_mem m))).add (wall m)).congr fun _ => (sub_add_sub_cancel ..).trans (sub_sub ..)
    rw [(same a).2.2]; exact wall m
  filter_upwards [(tendsto_id.atTop_mul_const ν0).eventually (fat x m c), eventually_ge_atTop 0] with t k t0
  rw [(same true).2.1, (same true).2.2] at k
  change IsConvex ((t * ν) • L.1 - (C.classes.far.H + C.classes.far.Z) ∘ Exact.thin c ∘ place s x.1) at k
  exact (k.add (((first.add (convex_sum cw)).add cz).const_mul t0)).congr fun _ => by dsimp; rw [eU]; dsimp; ring

omit [Divisors P] in
theorem sum_comp (l : List (P → ℝ)) (f : P → P) : l.sum ∘ f = (l.map (· ∘ f)).sum := map_list_sum (LinearMap.funLeft ℝ ℝ f) l

theorem exists_countable_test_families (sound : IsSound w) (middle : IsMiddle w mid) {A : ℝ} (A1 : 1 ≤ A) : ∃ B ≥ 1, ∀ s, ∃ ρ : ℕ → Rig w s,
    (∀ n, (ρ n).b.B = (2 * exp (s ^ 2)) ^ (frank G.n - 1 + 1) * B) ∧ ∀ᶠ S in scales X (pencils w), IsSaturatedBaseScale w s S → ∃ n, (ρ n).Fits mid A S := by
  obtain ⟨B, one, h⟩ := exists_rig sound
  refine ⟨(8 * A) ^ (frank G.n - 1 + 1) * B, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) one, fun s => ?_⟩
  obtain ⟨L, h⟩ := h s
  choose ρ eB eU using fun n : ℕ => h (2 * exp (s ^ 2) * (8 * A)) (by nlinarith [Real.one_le_exp (sq_nonneg s)]) (n + 1)⁻¹ (by positivity)
  have moved {x} (m : x ∈ w.l) (F : _ → ℝ) : (F ∘ place (C := C) s x.1) ∘ mid = fun q => F ((place s x.1 q).1, 0) := funext fun q => by simp [place, middle.factor x m]
  have low : X.IsLow (pencils w) ((walls w s).sum ∘ mid) := by
    rw [sum_comp]
    refine List.sum_induction _ (fun _ _ => .add) (.of_mem (zero_mem _)) (List.forall_mem_map.2 (List.forall_mem_append.2
      ⟨List.forall_mem_map.2 fun x m => .of_mem ?_, List.forall_mem_map.2 fun υ m => .of_mem (Set.mem_of_eq_of_mem (funext fun q => ?_) (X.lows _).zero_mem)⟩))
    · exact Set.mem_of_eq_of_mem ((moved m _).trans (funext fun q => by simp [Exact.thin, Prod.map])) ((sound.wall s x m).2 0)
    obtain m | m := List.mem_append.1 m <;> obtain ⟨y, k, rfl⟩ := List.mem_map.1 m
    exacts [by simp [middle.factor y k], by simp [middle.spare y k]]
  have lz : X.IsLow (pencils w) (C.fast ∘ w.σ) := (Five.isLow_leg sound.unit).1
  refine ⟨ρ, fun n => by rw [eB, mul_pow, mul_assoc], ?_⟩
  filter_upwards [scales_base (((low_walls sound s).add lz).add (low.add lz)), scales_convex (Divisors.add_mem L.2 (middle.pulls L.2))] with S mW mL heavy
  have A0 : 0 < A := by linarith
  obtain ⟨⟨t, -, base⟩, n, tiny⟩ := And.intro (S.sub mW) (((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const (mul_pos two_pos A0)).eventually
    (eventually_dominates S mL)).exists
  have few : ((rounds w s).length : ℝ) ≤ 4 := by have := w.few; exact_mod_cast (by simp [rounds]; omega : (rounds w s).length ≤ 4)
  have cU : IsConvex (exp (s ^ 2) • S.U.1) := Divisors.smul_mem (exp_pos _).le S.U.2
  have x := convex_above cU (List.forall_mem_append.2 ⟨List.forall_mem_map.2 (heavy.factor · · |>.1), List.forall_mem_map.2 heavy.middle⟩) few
  have y := convex_above (l := (rounds w s).map (· ∘ mid)) (t := 4) cU (List.forall_mem_map.2 <| List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun x m => moved m _ ▸ heavy.middle x m, List.forall_mem_map.2 fun x m => (heavy.middle x m).congr fun q => by simp [place, middle.factor x m]⟩)
    (by rwa [List.length_map])
  rw [← sum_comp] at y
  change IsConvex (_ - (rounds w s).sum) at x
  refine ⟨n, A * t, ((((x.add y).const_mul (c := (16 * exp (s ^ 2))⁻¹) (by positivity)).add (IsConvex.const_mul base.2 A0.le)).add
    (IsConvex.const_mul tiny.2 (c := A / (n + 1)) (by positivity))).congr fun q => ?_⟩
  rw [eU]; dsimp; rw [middle.base]; field_simp; ring

end FormsAsCovers.Summit.Far.Short
