import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.PolarisationChoice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.SequenceLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.MultipleCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.WallExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.BoundReduction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Main Fibres Joint
open Short (Rig Pick IsMiddle Sequence primeClassSize)
open Transport (cost cost_twist_constant_pos)
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X}

variable (ι d d₀) in
structure UniversalConstants where
  z : Line.Sizes d₀ d (Fintype.card ι)
  (N₀ o : ℕ)
  c₀ : ℝ
  N : ℕ
  C : ℝ
  (K t : ℕ)
  m : ℝ

section
variable (u : UniversalConstants ι d d₀) {f : Line.Product ι X₀ X} {β : Scales.Band P} {k : List (Scales.LinePolynomialData d β)} (W : Global.Walls f k) {H₀ : (convex P₀).Convex} {H : (convex P).Convex}
  {Z V : P → ℝ} {K : ℝ} (E : Sequence X H.1 Z V ∅ K)

def IsTrue (k : List (Scales.LinePolynomialData d β)) (M e : ℝ) {i} (T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes (E.h i))) : Prop := (T.IsPlain ∧ T.γ = (convex P).polar _) ∧
  ∀ {Y : X.Over} {S : Type} [Ring S] [Algebra ℚ S] [RamanujanBound.BigLength S] {F : (Y.all.axes (E.h i)).Mod S}, Scales.IsThickOnMajorant F →
    |(4 ^ E.n i) ^ k.length * Scales.global k _ F.obj.chi - M * T.t.sum fun a t => t * F.obj.chi a| ≤ e * Transport.size ((convex P).polar _) F

def CornersHaveSmallPureTests {J : Type} (κ : J → P → ℝ) (L : Line.Levels f.lines H₀ H) (M e ε a : ℝ) (n m i : ℕ) : Prop :=
  ∃ (T : _) (q : f.lines.Fits H₀ (E.h i)) (𝒱 : FormsAsCovers.Bound.Flat.Values) (B : Line.SecMod 𝒱.R X (E.h i)) (g : J → Deg (E.h i)) (l v : ℝ), ∃ μ > 0, IsTrue E k M e T ∧
    (∀ j, (g j).1 ≤ (4 ^ (n + d + 1) * 2 ^ m : ℝ) • κ j) ∧
    Subquotient₃.IsNearlyRegularOnWindow B g (u.K + d + 1) (μ * e) l (fun _ => μ * u.m) ∧ Subquotient₃.HasApproximateTest B T u.o u.N₀ u.c₀ (μ * e) v ∧ |v - μ * Covers.value E T u.t| ≤ μ * e ∧
    ∀ j ≤ d, ∀ s {U : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (J : Line.Power 𝒱.R U) ⦃Q⦄, ∀ μ' ∈ Set.Icc 0 (u.C * (μ * u.m)),
      L.IsRounded u.z n (((B.rows q (Global.offset q ((convex P).polar _) u.N (4 ^ (n + d + 1) * 2 ^ m) j s)).free L.fits (u.z.period n)).map J.J) (2 * μ') (ε * μ') Q →
        (4 ^ n) ^ Fintype.card ι * |W.test (2 ^ m) H Q.obj.chi| ≤ μ * a

end

variable (f : Line.Product ι X₀ X)

structure AreCuts {J : Type} [Fintype J] [Nonempty J] {β : Scales.Band P} (k : List (Scales.LinePolynomialData d β)) (j : ℕ) (Ω : J → P → ℝ) (D : P → ℝ) : Prop where
  under : β.Under j 2⁻¹ (Finset.univ.inf' Finset.univ_nonempty Ω) (Scales.lines k)
  each (i) : IsConvex (-Ω i) ∧ Ω i ≤ Ω i ∘ Global.middle f
  dom (i) : (convex P).Dominates D (Ω i)⁺

structure AreTrue {s} (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) {ρ : Rig w s} {pick} (W : Global.Walls R.along.toProduct (ρ.lineTestList pick)) : Prop where
  low : ∃ A, ∀ p, W.Z (Global.middle R.along.toProduct p) ≤ A * (ρ.b.z p + max (-Exact.Theta.theta (Exact.scale (-s) (C.pr (w.σ p)))) 0)
  comes : R.Comes (W.Z ∘ Global.middle R.along.toProduct) ∧ R.Comes ((((ρ.lineTestList pick).length : ℝ) • ρ.b.Z - W.Z) ∘ Global.middle R.along.toProduct)

variable (turn) in
def HasSmallCornerTestsOnStrips (u : UniversalConstants ι d d₀) (U : P → ℝ) (K : ℝ) {s} (ρ : Rig w s) (pick : Pick w) (y : P → ℝ) (a : ℝ) : Prop :=
  ∃ R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det, R.Serves w ∧ R.along.toProduct = f ∧ ∀ W : Global.Walls R.along.toProduct (ρ.lineTestList pick), AreTrue R W →
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (Ω : ℕ → ℕ → J → _) (B : ℕ → _) (D₀ : ℕ → ℕ → _), (∀ l, IsLevel R s (B l) ∧ 0 ≤ B l) ∧
    (∀ᶠ l in atTop, ∀ᶠ j : ℕ in atTop, AreGiven R (B l) ((j : ℝ) • tips w s - y)⁺ (D₀ l j) ∧ AreCuts f (ρ.lineTestList pick) l (Ω l j) (D₀ l j)) ∧
    ∀ᶠ H in polars P, IsFirst f (U + (4 : ℝ) • ρ.b.U) H → ∀ (t γ : ℕ) (norm : ℝ) (g : Line.Levels R.along.lines (Short.polarisationWithoutLines R H) H), Weighs W t H →
      g.h.1 = (8⁻¹ : ℝ) • H.1 - (8 * t : ℝ)⁻¹ • W.S →
      ∃ M > 0, ∃ A, ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ l in atTop, ∀ᶠ j : ℕ in atTop, ∀ ⦃r Z D b⦄, Chosen R W (B l) (D₀ l j) (strip w s y j) r (4 ^ γ) t H Z D b → ∃ᶠ x : ℝ in 𝓝[>] 0,
        ∀ L : ℕ → _, (∀ m, W.IsLow D (fun i => (4 ^ (n + d + 1) * 2 ^ m : ℝ) • x • (Ω l j i)⁺) (8 * t) u.z g n m (L m)) →
          (∀ m ⦃V : FormsAsCovers.Bound.Flat.Values⦄ ⦃Q : (X.self.all.axes H).Mod V.R⦄, Wide.IsKilled (L m) Q → |W.value (2 ^ m) Q| ≤ (L m).norm norm n * Transport.size ((L m).pol n) Q) →
          ∃ x' > (0 : ℝ), ∀ E : Sequence X H.1 Z (x' • (strip w s y j)⁺) ∅ K, E.IsLong (C.fast ∘ w.σ) b → ∀ e > 0, ∃ i m, n + d + 1 + m = γ + E.n i ∧
            CornersHaveSmallPureTests u W E (fun i => x • (Ω l j i)⁺) (L (2 * m)) M e ε (exp s ^ Fintype.card ι * a + A * ε) n (2 * m) i

variable (turn w) in
def ExistsSmallCornerTests : Prop := ∃ (z : _) (N₀ o p least : ℕ) (U : (convex P).Convex), ∃ c₀ ≥ 0, ∀ N ≥ least, ∀ c > 0, ∀ᶠ K in atTop, ∃ t W, ∃ m > 0, ∀ᶠ s : ℚ in atTop, ∀ (ρ : Rig w s) pick, ∀ φ ∈ flats C.classes,
  (∃ K : ℕ, ∀ p, 0 < placeClassProfile w s p → flat w s φ p ≤ placeClassProfile w s p + K * C.fast (w.σ p)) →
    HasSmallCornerTestsOnStrips turn f ⟨z, N₀, o, c₀, N, c, K, t, m⟩ U W ρ pick (flat w s φ) (s ^ p * primeClassSize w s)

def IsFirst.levels {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {U H} (first : IsFirst R.along.toProduct U H) (mem : ∀ e, Line.pole R.along.υ e ∈ Deg H) (h : Deg H)
    (above : IsConvex (h.1 - (16⁻¹ : ℝ) • H.1)) (le : (16⁻¹ : ℝ) • H.1 ≤ h) : Line.Levels R.along.lines (Short.polarisationWithoutLines R H) H where
  fits := (Short.levels R first.large first.slow.choose_spec.middle mem).fits
  h := h
  kill := ∅
  ample := ⟨_, by simp, above⟩
  nonneg := (smul_nonneg (by simp) first.large.nonneg).trans le
  large D := let ⟨c, z, l⟩ := Subquotient₃.exists_above first.large D
    ⟨c * 16, l.trans (le_of_eq_of_le (by module) (smul_le_smul_of_nonneg_left le (mul_nonneg z (by simp))))⟩

theorem eventually_weighs {f : Line.Product ι X₀ X} {β : Scales.Band P} {k : List (Scales.LinePolynomialData d β)} (W : Global.Walls f k) :
    ∀ᶠ H in polars P, Diagonal.IsLarge H.1 → ∀ᶠ t in atTop, Weighs W t H := by
  filter_upwards [polars_mem (Tests.Space.mem_div (Y := convex P) (((β.convex.1.add W.nef.1).add W.U.2).const_mul zero_le_two))] with H mem large
  filter_upwards [eventually_ge_atTop 1, (Transport.IsAmple.polar (A := X.self.all.rich H)).eventually ⟨_, mem⟩, large.eventually_le (W.nef.1.const_mul zero_le_two)] with t a b c
  exact ⟨a, b.2, c⟩

theorem isLevel_flat {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} (s φ) : IsLevel R s (flat w s φ) ∧ IsLevel R s (-flat w s φ) := by
  obtain ⟨ψ, e⟩ := Five.exists_moved (G := G) (-s) φ
  have each (c : ℝ) : IsLevel R s (c • fun p => (C.pr (w.σ p)).det.val ψ) := Eq.subst (funext fun p => map_smul (C.pr (w.σ p)).det.G ..) (IsLevel.unit (c • ψ.val))
  simp only [flat, e, ← neg_smul]; exact ⟨each _, each _⟩

theorem polars_first {p : ℕ → _ → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ H in polars P, p n H) : ∀ᶠ H in polars P, ∀ᶠ n in atTop, p n H :=
  (eventually_countable_forall.2 fun n => eventually_imp_distrib_left.2 (id (α := ∀ᶠ H in polars P, p n H))).mono fun _ => h.mono

theorem exists_rat_small (c : ℝ) {a : ℝ} (pos : 0 < a) : ∃ q : ℚ, (0 : ℝ) < q ∧ c * q < a :=
  let ⟨_, z, small⟩ := exists_pos_mul_lt pos |c|; (exists_rat_btwn z).imp fun q ⟨z, l⟩ => ⟨z, lt_of_le_of_lt (by grw [le_abs_self c, l.le]) small⟩

set_option maxHeartbeats 1600000 in
theorem ExistsSmallCornerTests.hasStrips [Nonempty ι] [f.IsPerfect] (lows : ExistsSmallCornerTests turn w f) (sound : IsSound w) (middle : IsMiddle w (Short.middle f)) (inscribes : X.NearlyContainsPolytopes)
    (card : w.spare.length + w.l.length = Fintype.card ι) (lines : ∀ υ, υ ∈ w.l.map (fun x q => (x.1 q).2) ++ w.spare ↔ ∃ i, f.υ i = υ) : HasStrips w := by
  obtain ⟨z, N₀, o, p, least, U, c₀, c0, lows⟩ := lows
  obtain ⟨N, late, c, pc, bound⟩ := Global.exists_bound z N₀ o c0 least
  obtain ⟨K, bound, t, window, m, m0, lows⟩ := (bound.and (lows N late c pc)).exists
  obtain ⟨_, J0, c₁, p₁, deep⟩ := exists_onDeep ι X₀ turn sound middle card window (3 * d + t + 1)
  have same (p v) : Short.middle f (f.pair (f.fst p) v) = Short.middle f p := congrArg (f.pair · 0) (f.fst_pair ..)
  have fits : Global.Matches f w :=
    { card, lines, base := fun p v => by rw [← middle.base, same, middle.base]
      factor := fun x m p v => (Prod.mk.inj ((middle.factor x m _).symm.trans ((congrArg x.1 (same p v)).trans (middle.factor x m p)))).1 }
  obtain ⟨B₁, walls⟩ := (fits.eventually_walls sound).exists
  obtain ⟨V, cV, strips⟩ := exists_onStrips f sound middle inscribes J0 U.2 B₁
  refine ⟨p + 1, V, cV, ?_⟩
  filter_upwards [lows, Eventually.ratCast_atTop ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (c₁ * (c * ((d + 1) * 2 ^ Fintype.card ι * 4 ^ Fintype.card ι) + 2))))]
    with s lows ⟨s0, far⟩ k eq φ mem above
  obtain ⟨γ, lower, upper⟩ := exists_nat_pow_near (y := 4) (Real.one_le_exp s0.le) (by simp)
  obtain ⟨a, ea⟩ : ∃ a : ℝ, (s : ℝ) ^ p * primeClassSize w s = a := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [← ea]; unfold primeClassSize; positivity
  rw [ea] at lows; rw [pow_succ', mul_assoc, ea]
  refine (strips (pick := ⟨k, eq⟩) (a := c₁ * ((c * ((d + 1) * 2 ^ Fintype.card ι * 4 ^ Fintype.card ι) + 2) * a)) fun ρ large => ?_).imp
    fun _ => .imp_right (.imp_right (OnStrips.mono · (by rw [sub_self]; exact .zero) (by grw [← far, mul_assoc c₁])))
  obtain ⟨R, serves, rfl, lows⟩ := lows ρ ⟨k, eq⟩ φ mem above
  obtain ⟨W, still, less, tied, comes, rest⟩ := walls ρ ⟨k, eq⟩ large
  obtain ⟨J, _, _, Ω, B₂, D₀, level, cuts, lows⟩ := lows W ⟨tied, comes serves, rest serves⟩
  have len := (ρ.length_lineTestList ⟨k, eq⟩).trans card
  choose B bound using fun t : ℕ => (bound W (8 * (t + 1 : ℕ)) (mod_cast by omega)).exists
  choose r δ δ0 bound using fun t (q : {q : ℚ // (0 : ℝ) < q}) => bound t q q.2
  filter_upwards [deep s _ ⟨one_le_pow₀ (by simp), lower⟩ ρ ⟨k, eq⟩ R W (a := (c * ((d + 1) * 2 ^ Fintype.card ι * 4 ^ Fintype.card ι) + 2) * a) serves rfl still (len ▸ less)
      (isLevel_flat s φ) (by positivity), lows, eventually_weighs W, eventually_all.2 fun e => polars_mem (Tests.Space.mem_div (Y := convex P) (R.map.base.convex (Short.pole_mem R e))),
    eventually_countable_forall.2 fun l => polars_mem (Tests.Space.mem_div (Y := convex P) (level l).1.1.convex),
    eventually_countable_forall.2 fun t => eventually_countable_forall.2 fun q => polars_first ((bound t q).mono fun n h => polars_first ((h.and cuts).mono fun l h =>
      polars_first (h.2.mono fun j k => h.1 (Ω := Ω l j) k.2.under k.2.each)))] with H deep lows weighs poles mem bound fixed
  obtain ⟨weight, weighs, heavy⟩ := ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually ((weighs fixed.large).and (eventually_ge_atTop (4 ^ γ : ℝ)))).exists
  dsimp only [Function.comp] at weighs heavy
  have w0 := one_pos.trans_le weighs.one
  have rest := weighs.round.add ((ρ.b.convex.1.add W.U.2).const_mul zero_le_two)
  obtain ⟨g, eg⟩ : ∃ g : Line.Levels R.along.lines (Short.polarisationWithoutLines R H) H, g.h.1 = (8⁻¹ : ℝ) • H.1 - (8 * (weight + 1 : ℕ) : ℝ)⁻¹ • W.S :=
    ⟨fixed.levels poles ((8⁻¹ : ℝ) • (convex P).polar H - (8 * (weight + 1 : ℕ) : ℝ)⁻¹ • ⟨W.S, Global.mem_deg W.nef.1 (((weight + 1 : ℕ) : ℝ) • (convex P).polar H).2
        ((rest.add W.nef.1).congr fun q => show _ = _ * H.1 q - _ by dsimp; ring)⟩)
      ((rest.const_mul (c := (16 * (weight + 1 : ℕ) : ℝ)⁻¹) (by positivity)).congr fun q => show _ = _ * H.1 q - _ * W.S q - _ * H.1 q by dsimp; field_simp; ring)
      (fun q => by
        have := mul_le_mul_of_nonneg_left (weighs.le q) (show 0 ≤ (16 * (weight + 1 : ℕ) : ℝ)⁻¹ by positivity)
        change _ * H.1 q ≤ _ * H.1 q - _ * W.S q
        exact sub_nonneg.1 ((sub_nonneg.2 this).trans_eq (by dsimp; field_simp; ring))), rfl⟩
  specialize bound weight; specialize δ0 weight
  generalize B weight = B, r weight = r, δ weight = δ at bound δ0
  obtain ⟨M, M0, A, lows⟩ := lows fixed (weight + 1) γ (B * cost d 1) g weighs eg
  obtain ⟨τ, eτ⟩ : ∃ τ : ℝ, τ = ((4 ^ γ) ^ Fintype.card ι)⁻¹ := ⟨_, rfl⟩
  have τ0 : 0 < τ := eτ ▸ by positivity
  have gain : τ * exp s ^ Fintype.card ι ≤ 4 ^ Fintype.card ι := by grw [upper.le, eτ, pow_succ, mul_pow, inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨ε, ε0, first⟩ := exists_rat_small (c * ((d + 1) * 2 ^ Fintype.card ι * τ * A + (τ * (B + 1) + 2 * M) * m)) a0
  obtain ⟨n, bound, lows⟩ := ((bound ⟨ε, ε0⟩).and (lows ε ε0)).exists
  obtain ⟨l, bound, cuts, lows⟩ := (bound.and (cuts.and lows)).exists
  refine deep (r := r ⟨ε, ε0⟩) fixed weighs heavy (level l) (mem l) ((bound.and (cuts.and lows)).mono fun j ⟨bound, ⟨given, cuts⟩, lows⟩ => ⟨_, given, fun Z D b chosen => ?_⟩)
  obtain ⟨lows, -, x, ⟨x0, -⟩, eD⟩ := And.intro (lows chosen) chosen.extra
  obtain ⟨x, lows, bound⟩ := (lows.and_eventually (bound (chosen.affords g eg) fun i => ⟨x⁻¹, ((inv_smul_eq_iff₀ x0.ne').2 eD).symm ▸ cuts.dom i⟩)).exists
  choose L low bound normed using bound
  refine (lows L low normed).imp fun x' => .imp_right fun lows E long => ?_
  obtain ⟨e, e0, fine, second⟩ := ((eventually_le_nhds (mul_pos (δ0 ⟨ε, ε0⟩) m0)).and (Hall.Angles.Ordinary.small_mul (cost d (3 * d + t + 1) + M + c * m) a0)).exists_gt
  obtain ⟨i, wall, same, T, q, _, F, kill, _, v, μ, μ0, ⟨plain, near⟩, killer, ripe, scores, score, corners⟩ := lows E long e e0
  have scale : (4 ^ (n + d + 1) * 2 ^ (2 * wall) : ℝ) = 4 ^ γ * 4 ^ E.n i := by rw [← pow_add, ← same, pow_mul, pow_add _ _ wall]; norm_num
  have key := bound (2 * wall) q (t := τ / M) (a := e / M) (by rw [scale, E.eq, smul_smul]; field_simp) (fun j => ⟨j, killer j⟩) ripe scores
    ⟨by positivity, by grw [fine]; exact (mul_left_comm ..).le⟩ plain.1 plain.2 (by positivity) (by positivity) (fun F thick => by
      rw [div_mul_eq_mul_div e, le_div_iff₀' M0]
      refine le_of_eq_of_le ?_ (near thick)
      rw [show ∀ y : ℝ, M * |y| = |M * y| from fun _ => by rw [abs_mul, abs_of_pos M0], eτ, scale, len, mul_pow]
      exact congrArg abs (by change _ * (_ - T.t.sum fun a t => t * F.obj.chi a) = _; field_simp)) corners
  replace near := near (Scales.thick_on_majorant_of_thick ((E.fine i).thick.twist ((3 * d + t + 1 : ℝ) • (convex P).polar (E.h i))))
  have := cost_twist_constant_pos d (3 * d + t + 1)
  grw [Transport.size_tw (A := (E.Y i).all.rich (E.h i)) (K := 3 * d + t + 1) (h := (convex P).polar (E.h i)) (E.h i).2 (Diagonal.dom_polar (by positivity) le_rfl), (E.modulus i).size, mul_one,
    funext (Transport.Frame.chi_shift (E.E i) _)] at near
  change |E.value (ρ.lineTestList ⟨k, eq⟩) (3 * d + t + 1) i - M * Covers.value E T t| ≤ _ at near
  replace near := (abs_sub_abs_le_abs_sub ..).trans near; replace score := (abs_sub_abs_le_abs_sub ..).trans ((abs_sub_comm ..).trans_le score)
  rw [abs_mul, abs_of_pos M0] at near; rw [abs_mul, abs_of_pos μ0] at score
  have last : M * |Covers.value E T t| ≤ M * e + c * ((d + 1) * 2 ^ Fintype.card ι * (τ * exp s ^ Fintype.card ι * a + τ * A * ε) + (e + (τ * (B + 1) + 2 * M) * ε) * m) :=
    le_of_mul_le_mul_left (by grw [mul_left_comm, sub_le_iff_le_add.1 score, key]; exact le_of_eq (by field_simp)) μ0
  grw [gain] at last
  exact ⟨i, by linarith only [near, last, first, second]⟩

end FormsAsCovers.Summit.Far.Long
