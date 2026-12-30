import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.FiniteTestAtPrime
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryExhaustion

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Short

open Filter Topology Main Fibres Joint
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Cusp (weight)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s : ℝ} {mid : P → P}

variable (C) in
def HasUnnormalisedClasses : Prop := ∀ (s : ℝ) a, ∃ c : ℂ, ‖c‖ = exp ((frank G.n - 1) / 2 * s) ∧
  Extends C.pr (C.classes.V ∘ Exact.place C.k (-s)) ((C.classes.far.ζ a).pull (Exact.place C.k (-s))) (weightOf C.N (c • G.φ) (cutoffAt G.n C.classes.ρ s)) (-s)

open FormsAsCovers.Tests FormsAsCovers.Tests.Global in
theorem exists_multiple {N} [NeZero N] (tame : Cusp.IsTame N G.φ) (s : ℝ) (a : ℂ) : ∃ c : ℂ, ‖c‖ = ‖a‖ * exp ((frank G.n - 1) / 2 * s) ∧ ∀ {pr : P → Graph.Pair G.n} {W ζ} {ρ : ℝ → ℝ},
    Extends (fun p => Exact.scale (-s) (pr p)) W ζ (weight N (a • G.φ) (ρ ·)) 0 → Extends pr W ζ (weightOf N (c • G.φ) (cutoffAt G.n ρ s)) (-s) := by
  obtain ⟨⟨ω, central⟩, g, e⟩ := And.intro (Grand.Cusp.exists_character G.bad G.α) (Cusp.mem_frames.1 (Exact.scalar_mem (n := G.n) s))
  have mem : g⁻¹ ∈ Subgroup.center _ := inv_mem (Subgroup.mem_center_iff.2 fun _ => Cusp.rep_injective (by simp only [map_mul, e, Exact.adelic_scalar_comm]))
  obtain ⟨z, ez⟩ := Matrix.GeneralLinearGroup.center_eq_range_scalar.le mem
  have eq h : G.φ (h * g⁻¹) = ω z * G.φ h := by rw [Subgroup.mem_center_iff.1 mem, ← ez]; exact central G.φ G.form z h
  have value (c : ℂ) (y : Lattices G.n N) : Cusp.value N (fun h => c * G.φ h) y = c * Cusp.value N G.φ y := by
    simpa [Cusp.value, Function.comp_def, Pi.zero_def] using (Function.apply_extend (c * ·) (Cusp.lattice N) (g := (G.φ ·⁻¹)) 0 y).symm
  refine ⟨a * ω z * exp ((frank G.n - 1) / 2 * s), by simp [-Complex.ofReal_exp], fun {pr W ζ ρ} h => ?_⟩
  convert h.move (pr' := pr) (x := ⟨_, Exact.scalar_mem s⟩) ⟨by simp [Exact.scale_chain, look, Exact.scalar_toGL, Exact.scalar_neg],
    by simp [Exact.scale_graph, position_toGL, Exact.scalar_det]⟩ using 1
  swap; simp
  rw [weightOf, Summit.Near.weight_turn, Summit.Near.weight_turn, moved_weight tame e]
  ext y
  simp only [weight, cutoffAt, eq, value, Exact.scalar_spot, sub_neg_eq_add]
  rw [mul_assoc (ρ _), ← Real.exp_add, mul_assoc (a * ω z), ← Complex.ofReal_mul, mul_left_comm (exp _), ← Real.exp_add]
  ring_nf; simp only [Real.exp_zero, mul_one]; ring_nf

set_option backward.isDefEq.respectTransparency true in
theorem extends_place {N k W ζ} [NeZero N] {F : Tests.Global.Lattices G.n N → ℝ} {pr : P → Graph.Pair G.n} (fam : Infinity.True.IsFamily pr) (h : Extends (Exact.moved k pr) W ζ F 0) (s : ℝ) :
    Extends (fun p => Exact.scale (-s) (pr p)) (W ∘ Exact.place k (-s)) (ζ.pull (Exact.place k (-s))) F 0 := by
  have := h.pull (Exact.pulls_place (P := P) (k := k) (-s)) (Tests.Global.isUnits_look ⟨fam.chains.2, fam.chains.3⟩ (Exact.scalar G.n (-s)))
  exact this

theorem eventually_hasUnnormalisedClasses : ∀ᶠ C : Choices G in choices G, HasUnnormalisedClasses C := eventually_choices.2 fun X => X.T.eventually_moved.mono fun k family => .of_forall fun _ => .of_forall fun N =>
  (eventually_extends N family (Nat.le_of_succ_le G.rank)).mono fun ε h A => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ K _ => .of_forall fun _ =>
    .of_forall fun _ _ _ s a => (exists_multiple (P := X.T.P) K.kit.suits.tame s (cond a 1 .I)).imp fun c ⟨norm, move⟩ => ⟨by cases a <;> simpa using norm, by
      have fam : Infinity.True.IsFamily X.pr := K.kit.suits.family
      refine Summit.Near.extends_mono (move (pr := X.pr) (ρ := K.ρ) ?_) (Summit.Near.le_wide K.outer _)
      rw [show cond a 1 Complex.I • G.φ = cond a G.φ (Complex.I • G.φ) by cases a <;> simp]
      exact extends_place fam (h (K.far.splits a) (K.far.valid a) (K.far.finite a)) s⟩

theorem isCutoff : IsCutoff 0 C.classes.ρ := C.classes.class_params_eq.2.2.1 ▸ C.classes.kit.suits.cutoff

variable (g : Tests.Hecke.Good G.n C.N)

theorem HasUnnormalisedClasses.exists_lifts (h : HasUnnormalisedClasses C) (s) (c : Pick w) : ∃ l : List (_ × ℂ), l.map Prod.fst = w.l.map (fun x q => C.pr (x.1 q).1) ∧ (∀ x ∈ l, ‖x.2‖ = exp ((frank G.n - 1) / 2 * s)) ∧
    letI Z := special (C.pr <| w.σ ·) g.v; ∀ ρ : Rig w s, Wild.AreLifts Z (weightTestProduct C.N G.φ l Z (cutoffAt G.n C.classes.ρ s)) (spare w s) (raw s c.k) (ρ.lineTestList c) := by
  choose a norm ext using h s
  have rank := Nat.le_of_succ_le G.rank
  have node := isNode_special w.factors.family g.v
  refine ⟨c.k.map fun x => (fun q => C.pr (x.1.1 q).1, a x.2), by simp [← c.eq], List.forall_mem_map.2 fun _ _ => norm _, fun ρ => ⟨?_, ⟨node.div, node.nonneg⟩, ?_, fun H => ?_⟩⟩
  · have all (x) (m : x ∈ c.k) : x.1 ∈ w.l := c.eq ▸ List.mem_map_of_mem m
    generalize c.k = k at all
    induction k with
    | nil => exact lifts_nil
    | cons x k old =>
      obtain ⟨m, rest⟩ := List.forall_mem_cons.1 all
      obtain ⟨-, unit, fam, det, -⟩ := w.factors.each _ m
      have z : IsSpecial (special (C.pr <| w.σ ·) g.v) C.N _ := (Wild.vanishingSubmodule_congr (d := d) (G := g) det).1 ▸ isSpecial fam rank g.not_mem
      have short := ((isCutoff (C := C)).cutoffAt (n := G.n) s).isShort (tame_smul C.classes.kit.suits.tame (a x.2))
      have e := (ext x.2).pull (ρ := fun q => (x.1.1 q).1) (fun _ c => (w.factors.each _ m).1 ((Lifting.toLine C.total).pulls c)) ⟨fam.chains.2, fam.chains.3⟩
      rw [Exact.Class.pull_pull, show (C.classes.V ∘ Exact.place C.k (-s)) ∘ (fun q => (x.1.1 q).1) = ρ.b.V from (ρ.serves _ m x.2).V.symm] at e
      exact (old rest).cons (Summit.Near.computes G.rank e z short) (e.exists_sum z.1).1 (z.isLocal short) node.div (Exact.div_of_concave ρ.b.concave) (Submodule.smul_mem _ _ unit)
  · refine .trans (.of_eq ?_) List.perm_append_comm
    rw [Rig.lineTestList, List.map_append, List.map_pmap, List.map_pmap, raw, List.map_map]
    exact congrArg₂ _ ((List.pmap_eq_map (f := id) ..).trans (List.map_id _)) (List.pmap_eq_map (f := fun x : ((P → C.T.P × ℝ) × ℂ) × Bool => exp s • fun q => (x.1.1 q).2) ..)
  have e : (ρ.lineTestList c).map (·.θ) = (spare w s).map (fun υ _ => .X (υ ⊔ 0)) ++ (raw s c.k).map fun x => x.1.poly (Exact.point ρ.b.V x.2) := by
    simp only [Rig.lineTestList, List.map_append, List.map_pmap, Scales.Source.Serves.theta_eq_poly_point, Scales.spare, List.pmap_eq_map, raw, List.map_map, (ρ.same _).1]; rfl
  replace e := congr((List.map (Layers.limit H (Tests.Cox.const d 0)) $e).prod)
  simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, Scales.limit_const] at e
  simp only [Scales.global, Scales.product, e, Prime.exact, points, map_list_prod, List.map_map]; rfl

def Rig.HasLocalTestBound (ρ : Rig w s) (c : Pick w) (U : P → ℝ) (D : Set (P → ℝ)) (a : ℝ) (t : (P → ℝ) → P → ℝ := id) : Prop := ∀ᶠ F in atTop, ∀ x concavity on, ∀ᶠ H in polars P, IsConvex (H.1 - U) →
  (∀ V : FormsAsCovers.Bound.Flat.Values, (Scales.Point.finite (b := ρ.b) x concavity on).Works V.R X.self.all H (ρ.lineTestList c)) → ∀ ⦃E : ℕ → Lift.Support (X.self.all.rich H)⦄ ⦃𝒦⦄,
  (∀ n, IsConvex (t (E n).h.1 - H.1) ∧ ∀ y ∈ ρ.lineTestList c, IsConvex ((E n).h.1 - (4 ^ n / exp s) • (y.υ ⊔ 0))) →
  (∀ n (V : FormsAsCovers.Bound.Flat.Values) (Q : (X.self.all.axes H).Mod V.R), (E n).Has Q → Scales.Lies (special (C.pr <| w.σ ·) g.v) Q ∧
    ((∀ y ∈ 𝒦, Grand.GradedComplexes.Kills y (CategoryTheory.CategoryStruct.id Q.obj)) → ∀ u ∈ D, Scales.Lies u Q)) →
  letI k := (ρ.lineTestList c).length; Wild.AreNearFaintTestsOn g (C.pr <| w.σ ·) F E 𝒦 x (fun n _ Q => (4 ^ n) ^ k * (Scales.Point.finite x concavity on).value (ρ.lineTestList c) Q) (exp s ^ k * a)

variable {g}

def IsModest (t : (P → ℝ) → P → ℝ) : Prop := ∀ u, IsConvex u → IsConvex ((16 : ℝ) • u - t u)

theorem isModest_id : IsModest (P := P) id := fun _ h => (h.const_mul (c := 15) (by simp)).congr fun _ => by dsimp; ring

theorem Rig.hasLocalTestBound_of_lifts {ρ : Rig w s} {c l U W u D a t} (lifts : letI Z := special (C.pr <| w.σ ·) g.v
      Wild.AreLifts Z (weightTestProduct C.N G.φ l Z (cutoffAt G.n C.classes.ρ s)) (spare w s) (raw s c.k) (ρ.lineTestList c) ∧ (∀ x ∈ l, IsSpecial Z C.N x.1) ∧ u ∈ insert Z D) (le : IsConvex (U - W))
    (h : ∀ᶠ F in atTop, ∀ᶠ H in polars P, IsConvex (H.1 - W) →
      Wild.IsFaintPlusBounded g (C.pr <| w.σ ·) X H (weightTestProduct C.N G.φ l (special (C.pr <| w.σ ·) g.v) (cutoffAt G.n C.classes.ρ s)) (a / Wild.pointsCostConstant d (ρ.lineTestList c).length) u F)
    (modest : IsModest t := by exact isModest_id) : ρ.HasLocalTestBound g c U D a t := h.mono fun F h x concavity on => by
  obtain ⟨lifts, special, mem⟩ := lifts
  obtain ⟨_, word, eq⟩ := Wild.exists_word C.classes.kit.suits.tame ((isCutoff (C := C)).cutoffAt (n := G.n) s) special
  filter_upwards [h, lifts.value_eq X concavity on, Wild.polars_bounded X (eq ▸ Wild.bounded_word (d := d) word),
    (ρ.lineTestList c).finite_toSet.eventually_all.2 fun y _ => polars_mem (unit_div y.unit)] with H h value bound deg above works E 𝒦 broad lies
  have := (h ((above.add le).congr fun _ => sub_add_sub_cancel ..)).on (D := E) (𝒦 := 𝒦) (l := (ρ.lineTestList c).map (·.υ)) (exp_pos s) (List.forall_mem_map.2 fun y m => ⟨y.unit, deg y m⟩)
    (fun n => (broad n).imp (fun k => ((modest (E n).h.1 (E n).ample.nef).add k).congr fun _ => sub_add_sub_cancel ..) List.forall_mem_map.2)
    (fun n V Q has => ⟨(lies n V Q has).1, fun k => mem.elim (· ▸ (lies n V Q has).1) ((lies n V Q has).2 k u)⟩)
    (fun V => value V (works V)) (bound X.self fun _ => Wild.isTest_ripeEulerChar _)
  rwa [List.length_map, mul_div_cancel₀ _ (Wild.pointsCostConstant_pos _).ne'] at this

set_option maxHeartbeats 800000 in
theorem IsWhole.exists_goodPrime_bound (whole : IsWhole w mid) (raws : HasUnnormalisedClasses C) (good : g.v ∉ G.bad) (t : (P → ℝ) → P → ℝ := id) (modest : IsModest t := by exact isModest_id) :
    ∃ U, IsConvex U ∧ ∃ p : ℕ, ∀ κ > 0,
    (∀ (s : ℚ) (ρ : Rig w s) c, ∀ a > 0, ∀ δ > 0, ∃ S, Summit.Boundary.Covers X (pencils w) majorant δ S ∧
      ∀ u ∈ S, (0 ≤ u ∧ u ∈ (convex P).Div ∧ u ∘ mid = u) ∧ ρ.HasLocalTestBound g c U {u} (κ * a)) ∧
    ∀ᶠ s : ℚ in atTop, ∀ (ρ : Rig w s) c, ρ.HasLocalTestBound g c U ∅ (κ * (s ^ p * primeClassSize w s)) t := by
  have rank := Nat.le_of_succ_le G.rank
  have tame := C.classes.kit.suits.tame
  have tempered (i) := (G.ramanujan _ good i).le
  choose l eq norm lifts using fun s c => raws.exists_lifts (w := w) g s c
  have factor {s c y} (m : y ∈ l s c) : ∃ x ∈ w.l, (fun q => C.pr (x.1 q).1) = y.1 := List.mem_map.1 (eq s c ▸ List.mem_map_of_mem m)
  have special (s c y) (m : y ∈ l s c) : IsSpecial (special (C.pr <| w.σ ·) g.v) C.N y.1 := by
    obtain ⟨x, m, e⟩ := factor m
    obtain ⟨-, -, fam, det, -⟩ := w.factors.each x m
    exact e ▸ (Wild.vanishingSubmodule_congr (d := d) (G := g) det).1 ▸ isSpecial fam rank g.not_mem
  obtain ⟨W, cW, e, A, A0, far⟩ := Wild.exists_far_bound_pow (G := g) (maps := w.l.map fun x q => (x.1 q).1) X w.factors.family rank C.family tame (G.form.satake _ good) (isCutoff (C := C)) tempered
    (by rw [List.forall_mem_map]; exact fun x m => ⟨(whole.lifting x m).pulls, (w.factors.each x m).2.2.1, (w.factors.each x m).2.2.2.1⟩)
  obtain ⟨f, temp, dvd⟩ := Prime.exists_tempered tempered
  have cover (s : ℚ) (c) := Wild.exists_boundary_cover_small_test (G := g) (X := X) (s := s) (l := l s c) (v := (factorBoundarySum w ·.1)) (B := ⟨_, convex_pencils w⟩) w.factors.family rank tame (isCutoff (C := C))
    (Real.log_pos (Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm g.v))) temp.monic.ne_zero (.zero (pencils_nonneg w)) whole.pulls whole.less
    (fun y m q => let ⟨x, m, e⟩ := factor m; by simp only [← e, whole.factor x m]) fun y m => by
      obtain ⟨x, m, e⟩ := factor m
      obtain ⟨-, -, fam, det, -⟩ := w.factors.each x m
      rw [← e]
      exact ⟨fam, det, whole.isSolid m, Wild.recurs_factor fam rank det (tame_smul tame _) (satake_smul (G.form.satake _ good) _) isCutoff dvd s⟩
  obtain ⟨U, cover⟩ := (eventually_countable_forall.2 fun s => eventually_countable_forall.2 (cover s)).exists
  refine ⟨U.1 + W, Divisors.add_mem U.2 cW, e * w.l.length + 1, fun κ κ0 => ⟨fun s ρ c a a0 δ δ0 => ?_, ?_⟩⟩
  · obtain ⟨S, covers, each⟩ := cover s c _ (div_pos (mul_pos κ0 a0) (Wild.pointsCostConstant_pos (d := d) (ρ.lineTestList c).length)) δ δ0
    refine ⟨S, whole.covers (by rwa [← eq s c, List.map_map]), fun u m => ⟨⟨(covers.1 u m).1, (covers.1 u m).2, ?_⟩,
      ρ.hasLocalTestBound_of_lifts ⟨lifts s c ρ, special s c, .inr rfl⟩ ((add_sub_cancel_left U.1 W).symm ▸ cW) (each u m).2⟩⟩
    obtain ⟨v, rfl⟩ := (each u m).1
    exact funext fun q => congrArg v (whole.idem q)
  have cost := Wild.pointsCostConstant_pos (d := d) (w.spare.length + w.l.length)
  filter_upwards [(tendsto_ratCast_atTop_iff (R := ℝ).2 tendsto_id).eventually_ge_atTop 1, (tendsto_ratCast_atTop_iff (R := ℝ).2 tendsto_id).eventually_ge_atTop
    (((2 * (A * 2 ^ e)) ^ w.l.length + 1) * Wild.pointsCostConstant d (w.spare.length + w.l.length) / κ)] with s (one : 1 ≤ (s : ℝ)) (big : _ ≤ (s : ℝ)) ρ c
  refine ρ.hasLocalTestBound_of_lifts (modest := modest) ⟨lifts s c ρ, special s c, .inl rfl⟩ ((add_sub_cancel_right U.1 W).symm ▸ U.2) <| (far s (by linarith only [one]) fun y m =>
    ⟨(norm s c y m).le, let ⟨x, m, e⟩ := factor m; ⟨_, List.mem_map_of_mem m, e.symm⟩⟩).mono fun F h => h.mono fun H h above => (h above).mono ?_
  have large : 1 ≤ (s : ℝ) ^ (e * w.l.length) * primeClassSize w s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) <| one_le_pow₀ <| Real.one_le_exp <|
    mul_nonneg (div_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 (by omega))) zero_le_two) (by linarith only [one])
  rw [show (l s c).length = w.l.length by simpa using congrArg List.length (eq s c), show (ρ.lineTestList c).length = w.spare.length + w.l.length by simp [Rig.lineTestList, spare, ← c.eq]]
  refine le_trans (b := ((2 * (A * 2 ^ e)) ^ w.l.length + 1) * (s ^ (e * w.l.length) * primeClassSize w s)) ?_ ?_
  · rw [add_one_mul]
    refine add_le_add ?_ large
    grw [show (s + 1 : ℝ) ≤ 2 * s by linarith only [one], primeClassSize]; exact le_of_eq (by simp only [mul_pow, pow_mul]; ring)
  rw [div_le_iff₀ κ0] at big
  rw [le_div_iff₀ cost]; linear_combination (s ^ (e * w.l.length) * primeClassSize w s) * big

end FormsAsCovers.Summit.Far.Short
