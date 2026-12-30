import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SixPartsCriterion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CompatibilityPreserved
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ArbitraryDimension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Line

open RamanujanBound Transport Filter Topology
open Grand.Limit (Divisors IsConvex)
open Lift (numbers huge huge_pos lean)
open Wild.Base (surface Fn ConstantUltraPower)
open scoped NNReal

variable {P P' P₀ ι V E : Type} [Divisors P] [Divisors P'] [Graph.Meets 1 P₀] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' : ℕ} [NeZero d'] [AddCommGroup E] [Module ℚ E]
  {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {b : Far.Scales.Band P'}

structure PrimeToPointPath (Y : X₀.Over) (Ω : Submodule ℚ E) (ord : E →+ P' → ℝ) (val : E →+ P₀ → ℝ) (x : Bool → Far.Scales.Point b) where
  {I : Bool → Type}
  [finite : ∀ e, Finite (I e)]
  φ (e : Bool) : I e → Ω
  s (e : Bool) : Finset (I e)
  wide : Bool → P' → ℝ
  core (e : Bool) : ∃ ne, (s e).inf' ne (ord <| φ e ·) = wide e
  ends : (x false).core = wide false ⊓ b.V ∧ (x true).core = wide true
  regular (e i p) : 0 < wide e p → 0 ≤ ord (φ e i) p
  t : Ω
  zeros : b.z = ord t ⊔ 0
  {J : Type}
  [fintype : Fintype J]
  j₀ : J
  u : ℕ → J → Ω
  v : ℕ → E
  on (j p) : (∀ i, 0 < ord (u j i) p) → ord (u j j₀) p ≤ b.V p
  narrow (j : ℕ) (e C) : (∀ i, C ≤ ord (u j i)) → (x e).Narrows C (1 / (j + 1))
  {f g : P₀ → ℝ}
  R : ℕ → Boxes.Cross (surface Y ⊤) f
  X : ℕ → Boxes.Cross (surface Y ⊤) g
  shares (j : ℕ) : (R j).Shares (X j)
  takes (j : ℕ) : (R j).Takes (val <| φ false ·) (s false) (val <| u j ·) (val (v j)) (val t) ∧ (X j).Takes (val <| φ true ·) (s true) (val <| u j ·) (val (v j)) (val t)
  fibre (j : ℕ) : (R j).Divides 0 (val t) ∧ (X j).Divides 0 (val t)
  width : ∃ w, ∀ j, (X j).width ∈ Set.Icc 0 w
  {slow first last : P₀ → ℝ}
  {y ξ γ : (Fn Y)ˣ}
  monomial : Wild.Base.IsMonomial Y slow y
  framed (j : ℕ) : (R j).Framed slow first ξ ∧ (X j).Framed slow last γ
  meet : 0 < Graph.deg (Graph.cl slow⁺ * Graph.cl first⁺)
  vol : X₀.vol = Tests.volume

attribute [instance] PrimeToPointPath.fintype

variable (ι d d') in
structure Widths where
  (M N : ℕ)
  z : Sizes d d' (Fintype.card ι)
  pencils : ∃ e ≥ 0, HasPencils ι d d' M N e
  lands : ∃ a ≥ 1, HasLands ι d d' N a
  far : (numbers d').N < M ∧ M ≤ N ∧ (N ≤ z.N ∨ 3 * (N + 2) ≤ 16 * (z.M : ℕ))

theorem Widths.le (W : Widths ι d d') : (d' + 1 ≤ W.N ∧ (numbers d').b ≤ W.N) ∧ 3 * (W.N + 2) ≤ 16 * (W.z.M : ℕ) := by
  have := W.far; have := W.z.le; have := (numbers d').wide; omega

instance : Nonempty (Widths ι d d') := by
  have := (numbers d').wide
  obtain ⟨⟨e, e0, pencils⟩, a, a1, lands⟩ := And.intro (eventually_pencils ι d d' (L := (numbers d').N + 1) (by rw [Finset.mem_Icc]; omega)) (eventually_lands ι d d')
  obtain ⟨N, pencils, lands, big⟩ := (pencils.and (lands.and (eventually_gt_atTop (numbers d').N))).exists
  obtain ⟨z, le⟩ := exists_sizes d d' (Fintype.card ι) N
  exact ⟨_, N, z, ⟨e, e0, pencils⟩, ⟨a, a1, lands⟩, Nat.lt_succ_self _, big, .inl le⟩

namespace PrimeToPointPath

section

variable {Ω : Submodule ℚ E} {ord : E →+ P' → ℝ} {val : E →+ P₀ → ℝ} {x : Bool → Far.Scales.Point b} (r : PrimeToPointPath Y Ω ord val x) (lineTestList : List (Far.Scales.LinePolynomialData d' b))

abbrev reference (j : ℕ) := (r.framed j).1.reference r.vol r.monomial r.meet

structure Fine (κ : ℝ≥0) (H : (Summit.convex P').Convex) : Prop where
  under : ord r.t ∈ Deg H ∧ ord r.t ⊔ 0 ∈ Deg H
  parts : r.wide false ⊔ 0 ∈ Deg H ∧ b.V ⊔ 0 ∈ Deg H ∧ (x false).core ⊔ 0 ∈ Deg H
  agrees (n : ℕ) : ∀ w > 0, ∀ᶠ j in atTop, Far.Scales.Agrees lineTestList x (fun l i => ord (Far.Scales.deeper (r.u j) r.j₀ r.t l i).1) (some r.j₀) (1 + κ * 4 ^ n) w H
  works (e) ⦃A : Type⦄ [Ring A] (F : Tests.Filtration (Summit.convex P') d' A) (V : FormsAsCovers.Bound.Flat.Values) : (x e).Works V.R F H lineTestList
  classes (e) ⦃A : Type⦄ [Ring A] ⦃F : Tests.Filtration (Summit.convex P') d' A⦄ ⦃y h δ⦄ : Rate.Moves (F.deg H) .univ →
    (∀ i, ∀ k > (0 : ℕ), Lift.IsMonomial F ((k : ℝ)⁻¹ • ord (r.φ e i)) (y i k)) → IsAmple (F.rich H) h → 0 < δ → Nonempty (Lift.PointClass F (r.wide e) h (ord <| r.φ e ·) y (r.s e) δ)

variable {lineTestList} in
theorem eventually_fine (fat : Far.Scales.HaveWallsOfEachSlope lineTestList) (unit : ∀ φ, ord φ ∈ Grand.Limit.units P') (κ) : ∀ᶠ H in Fibres.polars P', r.Fine lineTestList κ H := by
  have each (m : ℕ) := eventually_atTop.1 <| (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), .of_forall fun _ => Nat.one_div_pos_of_nat.le⟩).eventually
    (fat.eventually_agrees (J := Option r.J) x (Nat.one_div_pos_of_nat (n := m)))
  choose start each using each
  have concavity : IsConvex (-r.wide false) := (r.core false).2 ▸ (Lift.eventually_lies (d := d') (fun _ => Divisors.unit_mem (neg_mem (unit _))) (r.core false).1).1
  have all := eventually_countable_forall.2 fun a : ℕ × ℕ × ℕ => each a.1 (start a.1 + a.2.1) le_self_add
    (Far.Scales.isCurve_deeper x (ord.comp Ω.subtype.toAddMonoidHom) (fun _ => unit _) (t := r.t) r.zeros.le (r.on _) (r.narrow _)) (1 + κ * 4 ^ a.2.2) (by simp)
  filter_upwards [all, eventually_all.2 fun e => (x e).eventually_works lineTestList fat.plain fat.low fat.fibre,
    eventually_all.2 fun e => have := r.finite e; Lift.eventually_class (d := d') (fun _ => unit _) _ (r.core e).2 (r.regular e),
    (Far.Scales.eventually_part_mem concavity).and ((Far.Scales.eventually_part_mem b.concave).and (Far.Scales.eventually_part_mem (x false).concave)),
    (Fibres.polars_mem (Tests.Space.mem_div (Y := Summit.convex P') (Divisors.unit_mem (unit r.t)))).and (Far.Scales.eventually_part_mem (Divisors.unit_mem (neg_mem (unit r.t))))]
    with H all works classes parts under
  refine ⟨under, parts, fun n w p => ?_, fun e _ _ F V => works e F V.R, classes⟩
  obtain ⟨m, small⟩ := exists_nat_one_div_lt p
  refine (eventually_ge_atTop (start m)).mono fun j l => ?_
  obtain ⟨j, rfl⟩ := exists_add_of_le l
  exact (all (m, j, n)).imp_right fun h c p => (h c p).imp fun _ => .imp fun _ => .imp_left <| .imp fun _ h _ _ _ _ _ _ _ _ Q broad lies =>
    (h broad lies).imp_right fun h e l => (h e l).trans (mul_le_mul_of_nonneg_right small.le (size_nonneg ..))

end

variable [Countable E] {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} (W : Widths ι d d')
  (L : Levels f.lines H H') {Λ₀ : Degrees (ConstantUltraPower Y) (Fn Y)} {deg : V → Deg H} {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Scalars f E F.act) {val : E →+ P₀ → ℝ}
  {x : Bool → Far.Scales.Point b} (r : PrimeToPointPath Y σ.Ω σ.ord val x) {lineTestList : List (Far.Scales.LinePolynomialData d' b)}

abbrev Classes := ∀ e, Lift.PointClass X'.self.all (r.wide e) L.h (σ.ord <| r.φ e ·) (σ.roots (r.φ e)) (r.s e) (W.N : ℝ)⁻¹

theorem Fine.nonempty {κ} (h : r.Fine lineTestList κ H') (moves : Rate.Moves (X'.self.all.deg H') .univ) : Nonempty (r.Classes W L σ) :=
  Classical.nonempty_pi.2 fun e => h.classes e moves (fun i k _ => σ.isMonomial_roots _ i k) L.ample (inv_pos.2 (Nat.cast_pos.2 (by have := W.le; omega)))

variable {W L σ r} (c : r.Classes W L σ) (lineTestList)

theorem Classes.le (e n) : L.pol n - (c e).D.h ∈ (X'.self.all.rich H').nef := by
  rw [(c e).eq, Levels.pol, add_sub_cancel_left]; exact PointedCone.smul_mem _ (by simp) L.fits.convex_ends

abbrev Classes.nil (e : Bool) : Set (Fn Y) := (fun i => σ.χ (((c e).k : ℚ)⁻¹ • r.φ e i : σ.Ω) |>.1) '' r.s e

abbrev Classes.first : Side W.N L σ val (r.wide false) (r.reference · |>.cross) r.u r.v r.t := ⟨c false, (r.fibre · |>.1), (r.takes · |>.1), r.width.imp fun a (h : ∀ j, (r.X j).width ∈ Set.Icc 0 a) j =>
  (Boxes.areReached (r.framed · |>.1) (r.framed · |>.2) r.shares r.vol r.monomial r.meet ⟨a, fun j => (h j).2⟩).1.width j ▸ h j⟩

abbrev Classes.last : Side W.N L σ val (r.wide true) r.X r.u r.v r.t := ⟨c true, (r.fibre · |>.2), (r.takes · |>.2), r.width⟩

variable {lineTestList} in
theorem broad {κ : ℝ≥0} (above : IsConvex (L.h.1 - b.U)) (low : IsConvex (b.U - b.Z)) (lines : ∀ y ∈ lineTestList, IsConvex (L.fits.ends.1 - (κ : ℝ) • (y.υ ⊔ 0))) (n : ℕ) :
    Far.Scales.IsBroad lineTestList X'.self.all (1 + κ * 4 ^ n) (L.pol n) :=
  have four : (0 : ℝ) ≤ 4 ^ n := by positivity
  ⟨L.ample_pol n, (above.add (L.fits.convex_ends.const_mul four)).congr fun _ => by simp [Levels.pol]; ring, by simp,
    fun y m => (((above.add low).add y.long).add ((lines y m).const_mul four)).congr fun _ => by simp [Levels.pol]; ring⟩

variable (d') in
def bound : ℝ≥0 := (60 * huge d' * (6 * huge d' + 3)).toNNReal

variable (ρ : Ray W.N deg (L.fits.mid L.h) F) (w : Fin 3 × Bool → Fin 3 × Bool → ℤ) (late : ∀ᶠ n in atTop, L.Late W.z n)
include late

theorem Classes.areSimple {C : ℝ≥0} (big : bound d' ≤ C) (e) {Λ : ℕ → Degrees (ConstantUltraPower Y) (Fn Y)} (tame : ∀ j, (Λ j).IsTame F.ring) (regular : ∀ j i, σ.IsRegular (Λ j) (((c e).k : ℚ)⁻¹ • r.φ e i : σ.Ω)) (t : ℕ → _) :
    Boxes.AreSimple (ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d')) C Λ (c.nil e) F.ring (fun n j => ρ.arrows W.z n (σ.value (Λ j)))
      fun n => Lift.Worlds.ruleOf (Lift.sixPartsOrZero ((c e).D.raise (L.pol n) (c.le e n)) (t n)) w := by
  obtain ⟨a, a0, pencils⟩ := W.pencils
  have := huge_pos (r := d')
  exact pencils.areSimple_sixPartsOrZero W.z ρ σ a0 W.far.1 late W.le.2 tame (c e) (c.le e) regular
    (fun j => Set.forall_mem_image.2 fun i _ => ⟨⟨∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central (σ.χ _).2 γ⟩, regular j i⟩) (fun i m => ⟨i, m, rfl⟩)
    (le_trans (by nlinarith) (Real.toNNReal_le_iff_le_coe.1 big)) _ w

theorem decides {dim κ} (D₀) (two : 2 ≤ dim) (fine : r.Fine lineTestList κ H') (sec : σ.HasOrders (S := surface Y ⊤) val) (broad : ∀ n, Far.Scales.IsBroad lineTestList X'.self.all (1 + κ * 4 ^ n) (L.pol n))
    (top : ∃ a : ℕ, ∀ p, Far.Scales.top lineTestList p ≤ a * L.fits.ends.1 p) (ne : F.act (ρ.row 1) (ρ.row 1) 1 ≠ 0) (bits : ∀ i j, w i j = 0 ∨ w i j = 1)
    (tame : ∀ j, (r.R j).degrees.IsTame F.ring ∧ (r.X j).degrees.IsTame F.ring) {t : Bool → ℕ → Fin 3 → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ}
    (test : ∀ e n i V, ((c e).D.raise (L.pol n) (c.le e n)).IsTest (t e n i V))
    (light : ∀ n i, ∃ α μ, huge d' * (|α| * (Far.Scales.localNorm lineTestList / (1 + κ * 4 ^ n) ^ lineTestList.length) + |μ| * huge d') ≤ 1 ∧
      ∀ e V Q, Far.Scales.Lies (x e).core Q → t e n i V Q = α * (x e).value lineTestList Q - μ * lean (L.pol n) Q) :
    letI R e n := Lift.Worlds.ruleOf (Lift.sixPartsOrZero ((c e).D.raise (L.pol n) (c.le e n)) (t e n)) w; letI k := ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d')
    Boxes.Dominated k (r.reference · |>.weaken D₀ two) F.ring (fun n j => ρ.arrows W.z n (σ.value (r.R j).degrees)) (R false) Lift.first →
      Boxes.Decides k dim D₀ r.X (c.nil true) F.ring (fun n j => ρ.arrows W.z n (σ.value (r.X j).degrees)) (R true) Lift.first := fun null => by
  have parts (e n k) : ∃ α μ, huge d' * (|α| * (Far.Scales.localNorm lineTestList / (1 + κ * 4 ^ n) ^ lineTestList.length) + |μ| * huge d') ≤ 1 ∧
      letI p e := (Lift.sixPartsOrZero ((c e).D.raise (L.pol n) (c.le e n)) (t e n) k).Matches lineTestList ((c e).D.raise (L.pol n) (c.le e n)) (x e) α μ; p false ∧ p e := by
    obtain ⟨α, μ, l, h⟩ := light n k.1
    simp only [Lift.sixPartsOrZero_eq _ _ (test _ n)]
    obtain ⟨i, _ | _⟩ := k
    · exact ⟨-α, -μ, by rwa [abs_neg, abs_neg], by constructor <;> exact ⟨rfl, fun V Q m => (congrArg Neg.neg (h _ V Q m)).trans (by ring)⟩⟩
    · exact ⟨α, μ, l, ⟨rfl, h _⟩, rfl, h _⟩
  have inside : ∀ e (V : FormsAsCovers.Bound.Flat.Values) (Q : (X'.self.all.axes H').Mod V.R), Far.Scales.Lies (r.wide e) Q → Far.Scales.Lies b.V Q → Far.Scales.Lies (x e).core Q
    | false, _, _, p, q => r.ends.1 ▸ p.both q fine.parts.1 fine.parts.2.1 (r.ends.1 ▸ fine.parts.2.2)
    | true, _, _, p, _ => r.ends.2 ▸ p
  have big : 10 * (Fintype.card (Fin 3 × Bool) * huge d') * (Fintype.card (Fin 3 × Bool) * huge d' + 3) ≤ bound d' := le_trans (le_of_eq (by rw [show Fintype.card (Fin 3 × Bool) = 6 from rfl]; ring)) (Real.le_coe_toNNReal _)
  obtain ⟨a, a1, lands⟩ := W.lands
  have fibre : ∃ a : ℕ, IsConvex ((a : ℝ) • (-σ.ord r.t ⊔ 0) - b.z) := ⟨1, by
    rw [Nat.cast_one, one_smul, r.zeros]; exact (negPart_sub_posPart (σ.ord r.t)).symm.subst (Divisors.unit_mem (neg_mem (σ.unit _)))⟩
  let _ : Algebra ℚ (Fn Y) := ((Grand.Variety.emb (ConstantUltraPower Y) (Fn Y)).toRingHom.comp (algebraMap ℚ _)).toAlgebra' (Wild.Base.commute_rat _)
  have reach := Boxes.areReached (r.framed · |>.1) (r.framed · |>.2) r.shares r.vol r.monomial r.meet (r.width.imp fun _ h j => (h j).2)
  have first := c.areSimple ρ w late le_rfl false (tame · |>.1) fun j i => Side.isRegular sec (Side.root (((r.takes j).1.regular i).admits le_rfl) (inv_nonneg.2 (c false).k.cast_nonneg))
  have last := c.areSimple ρ w late le_rfl true (tame · |>.2) fun j i => Side.isRegular sec (Side.root (((r.takes j).2.regular i).admits le_rfl) (inv_nonneg.2 (c true).k.cast_nonneg))
  refine Line.decides (R := (r.reference · |>.weaken D₀ two)) W.z ρ σ bits (ρ.const_pos W.z _ ne) ⟨reach.1.weaken D₀ two, reach.2.weaken D₀ two⟩
    (fun j => ⟨c.first.nil sec j, c.last.nil sec j⟩) (tame · |>.1) W.le.1 (first _) (last _) ?_ ?_ null
  · exact lands.areTied (R := (r.reference · |>.weaken D₀ two)) (x := fun _ => x false)
      a1 W.le.1 ρ late W.le.2 sec top fibre (.of_forall broad) (.of_forall fun n w p => (fine.agrees n w p).mono fun _ =>
      .imp_right fun h c p => (h c p).imp fun _ => .imp fun _ => .imp_left <| .imp fun _ h _ _ _ _ _ _ _ _ _ broad lies => (h broad lies).imp_right fun h _ => h false)
      fine.under (fun _ => inside false) c.first c.first (.of_forall (parts false)) big w
  · exact lands.areTied (R := (r.reference · |>.weaken D₀ two))
      a1 W.le.1 ρ late W.le.2 sec top fibre (.of_forall broad) (.of_forall fine.agrees) fine.under inside c.first c.last (.of_forall (parts true)) big w

end PrimeToPointPath

end FormsAsCovers.Summit.Far.Line
