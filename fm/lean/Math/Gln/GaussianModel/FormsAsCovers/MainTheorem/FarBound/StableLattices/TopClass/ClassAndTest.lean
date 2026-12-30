import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.PolarisationExcess
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.BranchMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPairing.GlobalData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LevelClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GlobalTestAgreement

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter _root_.FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors IsConvex)
open Grand.GradedComplexes (Kills)
open Lift (Frac numbers huge)
open _root_.FormsAsCovers.Summit.Far.Scales (Band LinePolynomialData strict)
open _root_.FormsAsCovers.Summit.Far.Global (middle tips)
open FormsAsCovers.Bound.Flat (Values)
open Fibres (polars polars_mem)
open scoped Grand.GradedComplexes NNReal

variable {P P' ι K Φ E V : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' N n w : ℕ} [NeZero d'] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Line.Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {Λ D : Degrees K Φ} [AddCommGroup E] [Module ℚ E] [Countable E] {b : Band P'} {k : List (LinePolynomialData d' b)} {t : ℚ} {a R B C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

namespace Strip
variable {Ω : Submodule ℚ E} (T : Strip Ω) {ord : E →+ P' → ℝ} (unit : ∀ φ, ord φ ∈ Grand.Limit.units P')

theorem core_anti (j) : T.core ord j ≤ T.core ord 0 := fun p => le_core.2 <| (le_core.1 (le_refl (T.core ord j p))).imp_left fun l =>
  l.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by simp) (posPart_nonneg (-ord T.ξ) p)) _)

variable (k ord) in
abbrev inner (j w : ℕ) : P' → ℝ := T.core ord j ⊓ strict k (w / 2)

include unit in
theorem under (h : T.Cuts ord b.V b.z) (pos : 0 < w) (j : ℕ) : b.Under j (w / 2) (T.inner k ord j w) (Far.Scales.lines k) :=
  ⟨neg_inf (α := P' → ℝ) .. ▸ Divisors.sup_mem (T.concave unit j) (Far.Scales.concave_strict k (by positivity)), fun p q => ⟨(min_le_left ..).trans (h.inside (lt_min_iff.1 q).1).1, by
    rintro _ ⟨y, m, rfl⟩; exact ((Far.Scales.le_top k p).2 y m).trans_lt ((inv_mul_lt_iff₀ (by positivity)).1 (sub_pos.1 (lt_min_iff.1 q).2))⟩⟩

variable (f) in
theorem walls_le (pos : 0 ≤ t) (m j : ℕ) : ∑ i, (-(ord (t • T.y.1) - (m : ℝ) • f.υ i) ⊔ 0) ≤ (m : ℝ) • tips f + (Fintype.card ι * t : ℝ) • (T.core ord j)⁻ := fun p => by
  have l : -ord T.y p ≤ (T.core ord j)⁻ p := (neg_le_neg (core_le (.inl false) p)).trans (le_max_left ..)
  have t0 : (0 : ℝ) ≤ t := mod_cast pos
  rw [Finset.sum_apply, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
  refine (sum_le_sum (g := fun i => m * |f.υ i p| + t * (T.core ord j)⁻ p) fun i _ => max_le ?_ (add_nonneg (by positivity) (mul_nonneg t0 (le_max_right ..)))).trans_eq
    (by simp [sum_add_distrib, tips, mul_assoc, mul_sum])
  change -(t * ord T.y p - m * f.υ i p) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (f.υ i p)) m.cast_nonneg, mul_le_mul_of_nonneg_left l t0]

include unit in
theorem eventually_inner (W : Global.Walls f k) (h : T.Cuts ord b.V b.z) (old : ∀ φ p, ord φ (middle f p) = ord φ p) : ∀ᶠ H' in polars P', ∀ᶠ l : ℝ in atTop, ∀ j, ∀ w > (0 : ℕ),
    ∀ ⦃𝒱 : Values⦄ ⦃Y : (X'.self.all.axes H').Mod 𝒱.R⦄, Far.Scales.Lies (T.core ord j) Y → Far.Scales.Lies ((ord T.y - l • tips f) ∘ f.stretch (w : ℚ)⁻¹) Y →
      Far.Scales.Lies (T.inner k ord j w) Y := by
  obtain ⟨r, r0, lines, -⟩ := W.lines
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ => (Lift.eventually_lies (d := d') (u := (cond · (T.core ord x.1) (ord T.y - (8 * r / x.2) • tips f))) (fun
    | true => T.concave unit _
    | false => (((Global.convex_tips f).const_mul (by positivity)).add (.of_unit (neg_mem (unit T.y)))).congr fun _ => (neg_sub ..).symm) univ_nonempty).2] with H' lies
  filter_upwards [eventually_ge_atTop (8 * r)] with l large j w pos 𝒱 Y x y
  refine (lies (j, w) (Bool.forall_bool.2 ⟨fun _ => y.mono fun p _ => ?_, fun _ => x⟩)).of_le 2 fun p q => ?_
  · have := Global.tips_nonneg f p
    refine sub_le_sub (le_of_eq (by rw [← old, middle, f.fst_stretch, old])) (?_ : 8 * r / w * tips f p ≤ l * tips f _)
    grw [Global.tips_stretch, large]; simp [div_eq_mul_inv, mul_assoc]
  have le (i) := inf'_le (cond · (T.core ord j) (ord T.y - (8 * r / w) • tips f)) (mem_univ i) p
  obtain ⟨-, on, y0, y⟩ := h.inside (q.trans_le (le true))
  have V0 : 0 < b.V p := by linarith only [y0, y]
  have : (w / 2 : ℝ)⁻¹ * Far.Scales.top k p ≤ b.V p / 2 := (inv_mul_le_iff₀ (by positivity)).2 <| (Far.Scales.top_le k).2 ⟨by positivity, fun x mem => by
    obtain ⟨i, e⟩ := lines x mem
    have : f.υ i p ≤ ord T.y p / (8 * r / w) := ((le_abs_self _).trans (single_le_sum (f := (|f.υ · p|)) (by simp) (mem_univ i))).trans
      ((le_div_iff₀' (by positivity)).2 (sub_nonneg.1 (q.le.trans (le false))))
    grw [← e, Pi.smul_apply, smul_eq_mul, this, y]; exact le_of_eq (by field_simp; ring)⟩
  have l : _ ≤ T.core ord j p := le true
  exact (div_le_iff₀' two_pos).1 (le_min (by linarith only [l, q]) (show _ ≤ b.V p - _ * _ by linarith only [l, on, this]))

end Strip

section
variable (W : Global.Walls f k) {deg : V → Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Scalars f E F.act) (T : Strip σ.Ω) (L : Levels f.lines H H')

variable (N n w t a R B) in
structure Top where
  g : Deg H'
  m : ℕ
  cls : Lift.PointClass X'.self.all (T.core σ.ord (W.depth n)) ((2⁻¹ : ℝ) • L.h) (σ.ord <| T.cut (W.depth n) ·) (σ.roots (T.cut (W.depth n))) univ (N : ℝ)⁻¹
  wall : ι → Frac 𝐀
  pencil (i : ι) : (wall i).IsPencil (σ.ord (t • T.y.1) - (m : ℝ) • f.υ i) (σ.x (t • T.y) * f.unit (Pi.single i m))
  pos : 0 ≤ t ∧ 0 ≤ g.1
  big : huge d' ≤ N ∧ 1 ≤ R ∧ 0 ≤ B
  nef : (2⁻¹ : ℝ) • L.h + g - N • ∑ i, (wall i).1.u.g ∈ (𝐀).nef
  le : ∃ m : ℕ, g.1 ≤ a • b.z + m • (T.core σ.ord (W.depth n))⁻ + N • ∑ i, (wall i).1.u.g.1
  mem : b.z ∈ Deg H' ∧ (T.core σ.ord (W.depth n))⁻ ∈ Deg H'
  late (e : ι × Bool) : f.lines.slope L.h e + N * m ≤ 2 ^ n
  lean : ∃ G, W.Bounded w H' (T.inner k σ.ord (W.depth n) w) G R (4 ^ n) B ∧ IsConvex (R • (L.h + g - N • ∑ i, (wall i).1.u.g).1 - (W.U.1 + G))
  lies {𝒱 : Values} {Y : (X'.self.all.axes H').Mod 𝒱.R} : Far.Scales.Lies (T.core σ.ord (W.depth n)) Y → (∀ i, Far.Scales.Lies (σ.ord (t • T.y.1) - (m : ℝ) • f.υ i) Y) →
    Far.Scales.Lies (T.inner k σ.ord (W.depth n) w) Y
  finite {𝒱 : Values} {Y : (X'.self.all.axes H').Mod 𝒱.R} {τ} : Far.Scales.IsGlued k b.z b.V (strict k 1) (Far.Scales.global k H') τ → Far.Scales.Off b.z Y →
    Far.Scales.Lies (T.inner k σ.ord (W.depth n) w) Y → τ (Lift.partAlongDirection Y) = W.value w Y
  walls_le : (N • ∑ i, (wall i).1.u.g).1 ≤ g.1

end

def HasTopClasses (W : Global.Walls f k) {Ω : Submodule ℚ E} (T : Strip Ω) (ord : E →+ P' → ℝ) (H' : (Summit.convex P').Convex) (C R B : ℝ) : Prop :=
  ∀ {K Φ V : Type} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ] [Grand.Variety.Serves K Φ] [Fintype V] {Λ : Degrees K Φ} {H} {deg : V → Deg H}
    {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Scalars f E F.act) (eq : Ω = σ.Ω) (L : Levels f.lines H H') ⦃N : ℕ⦄, ord = σ.ord → huge d' ≤ N →
      Rate.Moves (X'.self.all.deg H') .univ → IsConvex ((R / 2) • L.h.1 - W.U.1) →
        ∀ p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ w > (0 : ℕ), ∀ t : ℚ, (t : ℝ) ∈ Set.Icc 0 (n ^ p * w : ℝ) → Nonempty (Top N n w t (C * w / 16 ^ n) R B W σ (eq ▸ T) L)

set_option maxHeartbeats 1600000 in
theorem eventually_top [f.IsPerfect] (W : Global.Walls f k) (fat : Far.Scales.HaveWallsOfEachSlope k) : ∀ R ≥ 1, ∀ᶠ B in atTop, ∀ {E : Type} [AddCommGroup E] [Module ℚ E] [Countable E]
    {Ω : Submodule ℚ E} (T : Strip Ω) {ord : E →+ P' → ℝ} {C : ℝ≥0}, (∀ φ, ord φ ∈ Grand.Limit.units P') → T.Cuts ord b.V b.z →
      W.Z ∘ middle f ≤ (C : ℝ) • (b.z + (T.core ord 0)⁻) → ∀ᶠ H' in polars P', HasTopClasses W T ord H' (1 + C) R B := by
  obtain ⟨⟨M, M0, excess⟩, r, r0, lines, -⟩ := And.intro W.exists_excess W.lines
  refine fun R R1 => ((excess R (one_pos.trans_le R1)).and (eventually_ge_atTop 0)).mono fun B h => ?_
  obtain ⟨⟨n₀, excess⟩, B0⟩ := h.imp_left eventually_atTop.1
  intro E _ _ _ Ω T ord C unit cuts tame
  choose! g range convex bounded using fun n l w (pos : 0 < w) => excess n l w pos (T.under (k := k) unit cuts pos _)
  have div {u : P' → ℝ} (c : IsConvex u) := polars_mem (Tests.Space.mem_div (Y := Summit.convex P') c)
  have lies (n) (t : ℚ) (m : ℕ) := (Lift.eventually_lies (d := d') (u := Option.elim' (T.core ord (W.depth n)) (ord (t • T.y.1) - (m : ℝ) • f.υ ·)) (fun
    | none => T.concave unit _
    | some i => by simpa [sub_eq_add_neg] using! Divisors.add_mem (f.lines.convex_unit m i) (Divisors.unit_mem (neg_mem (unit (t • T.y.1))))) univ_nonempty).2
  filter_upwards [eventually_countable_forall.2 fun j => Lift.eventually_class (d := d') (u := (ord <| T.cut j ·)) (C := T.core ord j) (fun _ => unit _) univ_nonempty rfl
      fun i p l => l.le.trans (Strip.core_le i p), div b.convex_z, div (W.convex_fixed M0), eventually_countable_forall.2 fun j => div (Divisors.sup_mem (T.concave unit j) (Divisors.unit_mem (zero_mem _))),
    eventually_countable_forall.2 fun x : ℕ × ℚ × ℕ => lies x.1 x.2.1 x.2.2, eventually_countable_forall.2 fun w : ℕ+ => W.eventually_finite fat.plain fat.fibre w.pos,
    eventually_countable_forall.2 fun x : Set.Ici n₀ × ℕ+ => (div (convex _ x.1.2 _ x.2.pos)).and (bounded _ x.1.2 _ x.2.pos),
    eventually_countable_forall.2 fun x : ℚ × ℕ × ι => have c : IsConvex (ord (x.1 • T.y.1) - (x.2.1 : ℝ) • f.υ x.2.2) := by
      { simpa [sub_eq_add_neg] using! Divisors.add_mem (Divisors.unit_mem (unit (x.1 • T.y.1))) (f.lines.convex_unit (-x.2.1) x.2.2) }; (div c).and (div (Divisors.sup_mem c (Divisors.unit_mem (zero_mem _))))]
    with H' classes z fixed poles lies finite bounded walls
  intro K Φ V _ _ _ _ _ Λ H deg F σ eq L N same big moves above power
  subst eq same
  have N0 := Lift.huge_pos.trans_le big
  have grows := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  filter_upwards [eventually_ge_atTop n₀, (tendsto_pow_atTop_atTop_of_one_lt (r := (16 : ℝ)) (by simp)).eventually ((L.ample.smul (inv_pos.2 two_pos)).eventually ⟨_, fixed⟩),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * r), eventually_all.2 fun e => ((grows.const_div_atTop (f.lines.slope L.h e)).add
      ((tendsto_pow_const_div_const_pow_of_one_lt (power + 1) one_lt_two).const_mul (N : ℝ))).eventually_le_const (u := 1) (by simp)] with n l dom high late w pos t ⟨t0, less⟩
  obtain ⟨m, m0, less, late⟩ : ∃ m : ℕ, 0 < (m : ℝ) ∧ (t : ℝ) ≤ m * ((8 * r)⁻¹ * w) ∧ ∀ e, f.lines.slope L.h e + N * m ≤ 2 ^ n := by
    refine ⟨n ^ (power + 1), ?_⟩
    push_cast
    refine ⟨pow_pos (high.trans_lt' (by positivity)) _, less.trans ?_, fun e => (div_le_one (by simp)).1 (le_of_eq_of_le (by ring) (late e))⟩
    rw [pow_succ, mul_assoc, ← mul_assoc (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w.cast_nonneg ((one_le_div (by positivity)).2 high)) (by simp)
  obtain ⟨mem, bounded⟩ := bounded (⟨n, l⟩, ⟨w, pos⟩)
  have each (i : ι) : ∃ q : Frac (X'.self.all.rich H'), q.IsPencil (σ.ord (t • T.y.1) - (m : ℝ) • f.υ i) (σ.x (t • T.y) * f.unit (Pi.single i m)) := by
    refine Lift.IsMonomial.exists_pencil ?_ ?_ (walls (t, m, i)).1 (walls (t, m, i)).2
    · simpa [Pi.single_apply, apply_ite Rat.cast] using σ.isMonomial_wall (t • T.y) (Pi.single i m)
    simpa [sub_eq_add_neg] using! Divisors.add_mem (f.lines.convex_unit m i) (Divisors.unit_mem (neg_mem (unit (t • T.y.1))))
  choose wall pencil using each
  let G : Deg H' := ⟨g n w, (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ _ fixed)).1 mem⟩
  have room : IsConvex ((2⁻¹ : ℝ) • L.h.1 - (16 ^ n : ℝ)⁻¹ • W.fixed M) := by
    have := (X'.self.all.rich H').nef.smul_mem (r := (16 ^ n : ℝ)⁻¹) (by simp) dom.2
    rwa [smul_sub, inv_smul_smul₀ (by simp)] at this
  have half := room.add (convex n l w pos)
  refine ⟨⟨G + N • ∑ i, (wall i).1.u.g, m, (classes _ moves (fun i k _ => σ.isMonomial_roots _ i k) (L.ample.smul (inv_pos.2 two_pos)) (inv_pos.2 N0)).some, wall, pencil, ⟨mod_cast t0, add_nonneg (range n l w pos).1 (nsmul_nonneg ?_ N)⟩, ⟨big, R1, B0⟩, ?_,
    ⟨⌈(w / 16 ^ n * C : ℝ)⌉₊, add_le_add ((range n l w pos).2.trans fun p => ?_) (by simp)⟩, ⟨z, poles _⟩, late, ⟨_, bounded, ?_⟩, fun x y => ?_, fun glued off on => ?_,
    le_add_of_nonneg_left (range n l w pos).1⟩⟩
  · rw [Submodule.coe_sum]; exact sum_nonneg fun i _ => (pencil i).is.1
  · rw [← add_assoc, add_sub_cancel_right]; exact half.congr fun p => show _ = 2⁻¹ * L.h.1 p + g n w p by dsimp; ring
  · have : W.Z (middle f p) ≤ C * (b.z p + (T.core σ.ord (W.depth n))⁻ p) := (tame p).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (negPart_anti (T.core_anti (ord := σ.ord) _) p)) C.2)
    have z : 0 ≤ (T.core σ.ord (W.depth n))⁻ p := le_max_right ..
    rw [← Nat.cast_smul_eq_nsmul ℝ]; dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp]
    grw [this, ← Nat.le_ceil]; exact le_of_eq (by ring)
  · rw [← add_assoc, add_sub_cancel_right]
    exact ((above.add room).add (half.const_mul (sub_nonneg.2 R1))).congr fun p => by simp [G]; ring
  · refine (lies (n, t, m) (by rintro (_ | i) -; exacts [x, y i])).of_le 2 fun p q => ?_
    have le (i) := inf'_le (Option.elim' (T.core σ.ord (W.depth n)) (σ.ord (t • T.y.1) - (m : ℝ) • f.υ ·)) (mem_univ i) p
    obtain ⟨-, on, y0, y⟩ := cuts.inside (q.trans_le (le none))
    have V0 : 0 < b.V p := by linarith only [y0, y]
    have : (w / 2 : ℝ)⁻¹ * Far.Scales.top k p ≤ b.V p / 2 := (inv_mul_le_iff₀ (by positivity)).2 <| (Far.Scales.top_le k).2 ⟨by positivity, fun x mem => by
      obtain ⟨i, e⟩ := lines x mem
      have : f.υ i p ≤ t * σ.ord T.y p / m := (le_div_iff₀' m0).2 (by simpa [σ.ord_smul] using q.le.trans (le (some i)))
      grw [← e, Pi.smul_apply, smul_eq_mul, this, less, y]; exact le_of_eq (by field_simp; ring)⟩
    have l : _ ≤ T.core σ.ord (W.depth n) p := le none
    exact (div_le_iff₀' two_pos).1 (le_min (by linarith only [l, q]) (show _ ≤ b.V p - _ * _ by linarith only [l, on, this]))
  exact finite ⟨w, pos⟩ glued _ (Lift.sits_ripe_of_off_of_lies off (on.mono fun p _ => (min_le_right ..).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (half_le_self w.cast_nonneg)) (Far.Scales.le_top k p).1) _)))

namespace Top
variable {W : Global.Walls f k} {deg : V → Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {σ : Scalars f E F.act} {T : Strip σ.Ω} {L : Levels f.lines H H'}
  (x : Top N n w t a R B W σ T L) {𝒱 : Values} {Y : (X'.self.all.axes H').Mod 𝒱.R} {α μ : ℝ}

theorem half : (2⁻¹ : ℝ) • L.h + x.g ∈ (𝐀).nef := by simpa using add_mem x.nef (nsmul_mem (sum_mem (t := univ) fun i _ => (x.wall i).1.nef) N)

theorem bounded : ∃ G, W.Bounded w H' (T.inner k σ.ord (W.depth n) w) G R (4 ^ n) B ∧ IsConvex (R • (L.h + x.g).1 - (W.U.1 + G)) := x.lean.imp fun G => .imp_right fun big => by
  have nef : IsConvex (N • ∑ i, (x.wall i).1.u.g).1 := (𝐀).nef.toAddSubmonoid.nsmul_mem (sum_mem fun i _ => (x.wall i).1.nef) N
  generalize N • ∑ i, (x.wall i).1.u.g = A at nef big
  exact (big.add (nef.const_mul (zero_le_one.trans x.big.2.1))).congr fun _ => by simp; ring

theorem lean_le (on : Far.Scales.Lies (T.inner k σ.ord (W.depth n) w) Y) : |W.value w Y| ≤ L.norm (B * cost d' 1) n * size (L.pol n + x.g - N • ∑ i, (x.wall i).1.u.g) Y := by
  obtain ⟨G, bounded, big⟩ := x.lean
  have nef := x.nef; have R0 := zero_le_one.trans x.big.2.1
  generalize N • ∑ i, (x.wall i).1.u.g = A at nef big ⊢
  have ample : IsAmple 𝐀 (L.h + x.g - A) := by convert (L.ample.smul (inv_pos.2 two_pos)).add nef using 1; module
  rw [show L.pol n + x.g - A = L.h + x.g - A + (4 ^ n : ℝ) • L.fits.ends by unfold Levels.pol; module]
  generalize L.h + x.g - A = h at big ample
  have e : (h + (4 ^ n : ℝ) • L.fits.ends).1 = h.1 + (4 ^ n : ℝ) • tips f := by rw [← Global.ends_eq L.fits]; rfl
  refine (bounded.abs_value_le x.big.2.2 (by simp) (ample.add ((𝐀).nef.smul_mem (r := 4 ^ n) (x := L.fits.ends) (by simp) L.fits.convex_ends)) ?_ ?_ on).trans_eq
    (by unfold Levels.norm; ring) <;> rw [e]
  · exact (big.add ((Global.convex_tips f).const_mul (c := R * 4 ^ n) (by positivity))).congr fun _ => by simp; ring
  exact ((IsConvex.const_mul (show IsConvex h.1 from ample.nef) R0).add
    ((Global.convex_tips f).const_mul (mul_nonneg (sub_nonneg.2 x.big.2.1) (pow_nonneg zero_le_four n)))).congr fun _ => by simp; ring

abbrev levels : Levels f.lines H H' := ⟨L.fits, L.h + x.g, ∅, by convert (L.ample.smul (inv_pos.2 two_pos)).add x.half using 1; module, add_nonneg L.nonneg x.pos.2,
  fun A => let ⟨c, l⟩ := L.large A; ⟨|c|, l.trans (smul_le_smul' (le_abs_self c) (le_add_of_nonneg_right x.pos.2) (abs_nonneg c) L.nonneg)⟩⟩

theorem pol_eq : L.pol n + x.g = x.levels.pol n := add_right_comm ..

theorem above : L.pol n + x.g - (2⁻¹ : ℝ) • L.h ∈ (𝐀).nef := by
  convert add_mem x.half ((𝐀).nef.smul_mem (r := 4 ^ n) (by simp) L.fits.convex_ends) using 1; unfold Levels.pol; module

theorem small {g} (h : Dom 𝐀 ((N : ℝ)⁻¹ • (2⁻¹ : ℝ) • L.h) g) : Dom 𝐀 ((N : ℝ)⁻¹ • (L.pol n + x.g)) g :=
  (h.add (.zero ((𝐀).nef.smul_mem (inv_nonneg.2 N.cast_nonneg) x.above))).congr (by module) (add_zero _)

theorem narrow (i) : Dom 𝐀 ((N : ℝ)⁻¹ • (L.pol n + x.g)) (x.wall i).1.u.g := by
  have rest : L.pol n + x.g - (N : ℝ) • (x.wall i).1.u.g ∈ (𝐀).nef := by
    convert add_mem (add_mem x.nef (nsmul_mem (sum_mem (t := univ.erase i) fun i _ => (x.wall i).1.nef) N))
      (add_mem ((𝐀).nef.smul_mem (r := 4 ^ n) (by simp) L.fits.convex_ends) ((𝐀).nef.smul_mem (r := 2⁻¹) (by simp) L.ample.nef)) using 1
    rw [sum_erase_eq_sub (mem_univ i)]; unfold Levels.pol; module
  replace rest := (𝐀).nef.smul_mem (inv_nonneg.2 N.cast_nonneg) rest
  rw [smul_sub, inv_smul_smul₀ (Lift.huge_pos.trans_le x.big.1).ne'] at rest
  exact ⟨by simpa using add_mem (add_mem rest (x.wall i).1.nef) (x.wall i).1.nef, rest⟩

abbrev killer (i : ι) := (x.wall i).1.s (x.wall i).2

abbrev support : Lift.Support 𝐀 := letI S := x.cls.D.raise (L.pol n + x.g) (x.cls.eq.symm ▸ x.above); { S with
  kill := .range x.killer
  small := by
    rintro _ (m | ⟨j, rfl⟩)
    exacts [S.small _ (.inl m), ((x.wall j).1.deg _).symm ▸ (x.narrow j).of_le S.ample.nef (inv_anti₀ Lift.huge_pos x.big.1)] }

theorem has_iff : x.support.Has Y ↔ Far.Scales.Lies (T.core σ.ord (W.depth n)) Y ∧ ∀ i, Kills (x.killer i) (𝟙 Y.obj) := by
  rw [← (x.cls.cuts.raise (h := L.pol n + x.g) (x.cls.eq.symm ▸ x.above)).has]
  exact ⟨fun h => ⟨⟨h.1, h.2, fun _ m => (x.cls.cuts.none.2.le m).elim, h.4⟩, fun i => (Lift.kills_iff (f := 𝟙 Y)).2 ((Category.id_comp _).trans (h.3 _ ⟨i, rfl⟩))⟩,
    fun ⟨h, k⟩ => ⟨h.1, h.2, Set.forall_mem_range.2 fun j => (Category.id_comp _).symm.trans ((Lift.kills_iff (f := 𝟙 Y)).1 (k j)), h.4⟩⟩

theorem on (h : x.support.Has Y) : Far.Scales.Lies (T.inner k σ.ord (W.depth n) w) Y :=
  x.lies (x.has_iff.1 h).1 fun i => (x.pencil i).lies (n := 1) (by rw [pow_one]; exact (x.has_iff.1 h).2 i)

variable (α μ) in
def test (𝒱 : Values) (Y : (X'.self.all.axes H').Mod 𝒱.R) : ℝ := α * W.value w Y - μ * Lift.lean x.support.h Y

theorem isTest (light : huge d' * (|α| * (B / (4 ^ n) ^ Fintype.card ι * cost d' 1) + |μ| * huge d') ≤ 1) (𝒱) : x.support.IsTest (x.test α μ 𝒱) := by
  obtain ⟨G, bounded, big⟩ := x.bounded
  have R0 := zero_le_one.trans x.big.2.1
  have e : x.support.h.1 = (L.h + x.g).1 + (4 ^ n : ℝ) • tips f := (congrArg Subtype.val x.pol_eq).trans (by rw [← Global.ends_eq L.fits]; rfl)
  refine x.support.isTest_tilt (fun _ _ _ e _ _ _ => W.value_ext e) (fun Y h => bounded.abs_value_le x.big.2.2 (by simp) x.support.ample ?_ ?_ (x.on h)) light <;> rw [e]
  · exact (big.add ((Global.convex_tips f).const_mul (c := R * 4 ^ n) (by positivity))).congr fun _ => by simp; ring
  exact ((IsConvex.const_mul (show IsConvex (L.h + x.g).1 from x.levels.ample.nef) R0).add
    ((Global.convex_tips f).const_mul (mul_nonneg (sub_nonneg.2 x.big.2.1) (pow_nonneg zero_le_four n)))).congr fun _ => by simp; ring

abbrev parts (α μ : ℝ) := Lift.sixPartsOrZero x.support ![x.test α μ, 0, 0]

abbrev root (i : Bool ⊕ T.J) : σ.Ω := (x.cls.k : ℚ)⁻¹ • T.cut (W.depth n) i

theorem isWall (i) : σ.IsWall (x.wall i) (t • T.y) := ⟨Pi.single i x.m, by simpa [Pi.single_apply, apply_ite Rat.cast] using x.pencil i⟩

open Classical in
def value (q : Frac 𝐀) : Submonoid.center Φ := if q.1 ∈ x.support.charts then σ.χ (σ.exponent q) else ⟨0, Set.zero_mem_center⟩

theorem value_eq {q : Frac 𝐀} (m : q.1 ∈ x.support.charts) : ∃ θ ∈ insert 0 (Set.range x.root), q.RepresentsFunction (σ.x θ) ∧ σ.HasCharacterValue q θ ∧ x.value q = σ.χ θ := by
  obtain ⟨_, i⟩ := q; obtain ⟨j, (rfl : (x.cls.frac j).1 = _)⟩ := x.cls.charts.le m
  obtain ⟨θ, mem, is⟩ : ∃ θ ∈ insert 0 (Set.range x.root), Frac.RepresentsFunction ⟨_, i⟩ (σ.x θ) :=
    ((x.cls.pencil j).other i).elim (fun e => ⟨_, .inr ⟨j, rfl⟩, e ▸ (x.cls.pencil j).is⟩) fun is => ⟨0, .inl rfl, σ.one.symm ▸ is⟩
  have names := σ.represents_fraction_of_n_eq_two (q := ⟨_, i⟩) (x.cls.pencil j).two is
  exact ⟨θ, mem, is, names, (if_pos m).trans names⟩

theorem value_mem {𝓒 : Set Φ} (const : 0 ∈ 𝓒 ∧ 1 ∈ 𝓒) (roots : ∀ i, (σ.χ (x.root i)).1 ∈ 𝓒) (q) : (x.value q).1 ∈ 𝓒 := by
  by_cases m : q.1 ∈ x.support.charts
  · obtain ⟨_, rfl | ⟨i, rfl⟩, -, -, e⟩ := x.value_eq m <;> rw [e]
    exacts [by simpa using const.2, roots i]
  rw [value, if_neg m]; exact const.1

end Top
end FormsAsCovers.Summit.Far.Steady
