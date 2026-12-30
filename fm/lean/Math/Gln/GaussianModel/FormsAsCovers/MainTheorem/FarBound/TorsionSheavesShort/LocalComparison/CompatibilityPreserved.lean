import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CompatibleLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.UniformSimplicity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CriterionProof
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ChartsAbsorbPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Scalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Gauges

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes
open Grand.GradedComplexes (Kills)
open Grand.Limit (IsConvex)
open Lift (huge huge_pos lean partAlongDirection)
open Lift.Wider (Walled gap Bonds)
open Far.Scales (Lies)
open FormsAsCovers.Bound.Flat (Values)
open scoped NNReal Topology

variable {P P' P₀ ι V K Φ E J : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype J] {d d' N r : ℕ} [NeZero d'] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {L : Levels f.lines H H'} [Fintype V] [OpField K] [OpField Φ]
  [Grand.Variety.Consts K Φ] [Grand.Variety.Serves K Φ] {Λ₀ : Degrees K Φ} {deg : V → Deg H} [AddCommGroup E] [Module ℚ E] [Countable E]
  {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Scalars f E F.act) {S : Boxes.Surface K Φ P₀} {D₀ : S.Excess} (val : E →+ P₀ → ℝ) {g g' : ℕ → P₀ → ℝ}

local notation "𝐀" => X'.self.all.rich H'

def Scalars.HasOrders : Prop := ∀ φ, -val φ ∈ S.cone ∧ (σ.χ φ).1 ∈ S.sec (-val φ)

def _root_.FormsAsCovers.Summit.Far.Boxes.Cross.Admits {f} (Z : Boxes.Cross S f) (u : P₀ → ℝ) : Prop := ∃ c : ℕ, -u ≤ c • Z.A

theorem _root_.FormsAsCovers.Summit.Far.Boxes.Cross.Admits.smul {f u} {Z : Boxes.Cross S f} {t : ℝ} (h : Z.Admits u) (pos : 0 ≤ t) : Z.Admits (t • u) := h.elim fun c l =>
  ⟨⌈t * c⌉₊, by grw [← smul_neg, l, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; exact smul_le_smul_of_nonneg_right (Nat.le_ceil _) Z.nonneg⟩

theorem _root_.FormsAsCovers.Summit.Far.Boxes.Cross.Admits.add {f u v} {Z : Boxes.Cross S f} : Z.Admits u → Z.Admits v → Z.Admits (u + v)
  | ⟨a, x⟩, ⟨b, y⟩ => ⟨a + b, by rw [neg_add, add_smul]; exact add_le_add x y⟩

theorem _root_.FormsAsCovers.Summit.Far.Boxes.Cross.Divides.admits {f u v} {Z : Boxes.Cross S f} (pos : 0 ≤ u) : Z.Divides u v → Z.Admits v
  | ⟨c, c0, le⟩ => ⟨1, fun p => by
    have := nonneg_of_mul_nonneg_right (((pos.trans le) p).trans_eq (nsmul_eq_mul c (v p + Z.A p))) (Nat.cast_pos.2 c0)
    simp; linarith⟩

variable (N L) in
structure Side (core : P' → ℝ) (Z : ∀ j, Boxes.Cross S (g j)) (u : ℕ → J → σ.Ω) (v : ℕ → E) (t : σ.Ω) where
  {I : Type}
  {φ : I → σ.Ω}
  {s : Finset I}
  cls : Lift.PointClass X'.self.all core L.h (σ.ord <| φ ·) (σ.roots φ) s (N : ℝ)⁻¹
  fibre (j : ℕ) : (Z j).Divides 0 (val t)
  takes (j : ℕ) : (Z j).Takes (val <| φ ·) s (val <| u j ·) (val (v j)) (val t)
  width : ∃ w, ∀ j, (Z j).width ∈ Set.Icc 0 w

namespace Side
variable {σ val} {core : P' → ℝ} {Z : ∀ j, Boxes.Cross S (g j)} {u : ℕ → J → σ.Ω} {v : ℕ → E} {t : σ.Ω} (e : Side N L σ val core Z u v t) (j₀ : J)

theorem regular (j i) : (Z j).Admits (val (e.φ i)) := ((e.takes j).regular i).admits le_rfl

include e in
theorem deep (j) (l : ℕ) : (Z j).Admits (val (l • t.1)) := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]; exact ((e.fibre j).admits le_rfl).smul l.cast_nonneg

include e in
theorem clears (j) (l : ℕ) : (Z j).Admits (val (v j + l • t.1)) ∧ ∃ c : ℕ, ∀ p, 0 < (Z j).U p → 0 < (Z j).z p → min (val (v j + l • t.1) p) ((Z j).U p) ≤ c * (Z j).z p := by
  obtain ⟨c, h⟩ := (e.takes j).clears.exists
  refine ⟨map_add val .. ▸ ((e.takes j).den.admits le_rfl).add (e.deep j l), c + l * c, fun p x y => ?_⟩
  obtain ⟨t, -, meet, -⟩ := h p x y
  rw [Nat.cast_add, add_mul, Nat.cast_mul, mul_assoc]
  refine le_trans ?_ (add_le_add meet (mul_le_mul_of_nonneg_left t.2 l.cast_nonneg))
  rw [← min_add_add_right]
  exact min_le_min (by simp) (le_add_of_nonneg_right (mul_nonneg l.cast_nonneg t.1))

include e in
theorem kills (j) : ∃ c : ℕ, ∀ (l : ℕ) i, ∃ ψ, (Z j).Admits (val ψ) ∧ (Z j).Admits (val (v j + l • t.1 + (Far.Scales.deeper (u j) j₀ t l i).1 - ψ)) ∧
    ∃ a ≤ c, (Z j).U ≤ a • (val ψ + (Z j).A) := by
  choose c _ le using (e.takes j).kills
  refine ⟨univ.sup c, fun l i => ⟨v j + u j (i.getD j₀), map_add val .. ▸ ((e.takes j).kills _).admits (Z j).U_nonneg, ?_, _, le_sup (mem_univ (i.getD j₀)), map_add val .. ▸ le _⟩⟩
  cases i; exacts [by simpa using e.deep j 0, by simpa using e.deep j l]

theorem scalar (sec : σ.HasOrders (S := S) val) {f ψ} {Z : Boxes.Cross S f} (h : Z.Admits (val ψ)) :
    Z.Scalar (val ψ) (((Submonoid.subtype _).comp σ.χ.toMonoidHom).toHomUnits (.ofAdd ψ)) := ⟨(σ.χ ψ).2.comm, sec ψ, by simpa only [map_neg, neg_neg] using! sec (-ψ), h⟩

theorem root {f ψ} {Z : Boxes.Cross S f} (h : Z.Admits (val ψ)) {t : ℚ} (p : 0 ≤ t) : Z.Admits (val (t • ψ)) := by
  rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]; exact h.smul (mod_cast p)

theorem isRegular (sec : σ.HasOrders (S := S) val) {f ψ} {Z : Boxes.Cross S f} (h : Z.Admits (val ψ)) : σ.IsRegular Z.degrees ψ := h.imp fun _ l => S.mono l (sec ψ).2

theorem nil (sec : σ.HasOrders (S := S) val) (j) : (Z j).Kills r D₀ ((fun i => σ.χ ((e.cls.k : ℚ)⁻¹ • e.φ i : σ.Ω) |>.1) '' e.s) := by
  rintro _ ⟨i, m, rfl⟩
  obtain ⟨c, -, le⟩ := (e.takes j).nil i m
  refine (scalar sec (root (e.regular j i) (inv_nonneg.2 e.cls.k.cast_nonneg))).nil (c := c * e.cls.k) (.inr (le.trans ?_))
  rw [mul_smul, smul_add e.cls.k, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ e.cls.k, smul_inv_smul₀ (mod_cast e.cls.pos.ne')]
  exact nsmul_le_nsmul_right (add_le_add le_rfl (le_self_nsmul (Z j).nonneg e.cls.pos.ne')) _

theorem le (n) : L.pol n - e.cls.D.h ∈ (𝐀).nef := by rw [e.cls.eq, Levels.pol, add_sub_cancel_left]; exact PointedCone.smul_mem _ (by positivity) L.fits.convex_ends

abbrev support (n : ℕ) := e.cls.D.raise (L.pol n) (e.le n)

variable (r D₀) in
abbrev means {f} (Z : Boxes.Cross S f) (k : ℕ) := atTop.bind fun m => 𝓟 (.range fun W : Z.Mean r k m D₀ 4 => W.lat)

theorem eventually_means {f k} {Z : Boxes.Cross S f} {p : _ → Prop} : (∀ᶠ W in means r D₀ Z k, p W) ↔ ∀ᶠ m in atTop, ∀ W : Z.Mean r k m D₀ 4, p W.lat := by
  simp only [eventually_bind, eventually_principal, Set.forall_mem_range]

set_option maxHeartbeats 800000 in
abbrev cells (sec : σ.HasOrders (S := S) val) (n j) {w} (wide : (Z j).width ∈ Set.Icc 0 w) (tame : (Z j).degrees.IsTame F.ring) :
    Cells N σ (L.pol n) (4 * (w + 1)) core (Far.Scales.deeper (u j) j₀ t) (fun l => v j + l • t.1) t :=
  have scalar {ψ} := scalar (ψ := ψ) (Z := Z j) sec; have regular {ψ} := isRegular (ψ := ψ) (Z := Z j) sec
  have le : atTop.bind (means r D₀ (Z j)) ≤ (Z j).means r D₀ 4 := bind_mono le_rfl <| .of_forall fun k => le_principal_iff.2 <|
    eventually_means.2 ((eventually_ge_atTop k).mono fun m l W => ⟨m, l, W, rfl⟩)
  have deep := (Words.Lat.tendsto_deep (𝓐 := {F.ring}) (by simpa)).1 (tendsto_id'.2 (le.trans ((Boxes.Cross.exists_deep (X := Z j) (r := r) (D₀ := D₀)).choose_spec 4 (e.nil sec j) (by simpa))))
  { tame, 𝓦 := means r D₀ (Z j), cls := e.cls, le := e.le n, fibre := fun _ p => regular (root ((e.fibre j).admits le_rfl) p), deep := deep.1
    regular t p := ⟨fun i => regular (root (e.regular j i) p), fun l => ⟨regular (root (e.clears j l).1 p), fun i => by
      obtain ⟨ψ, x, y, -⟩ := (e.kills j₀ j).choose_spec l i
      exact regular (root (by simpa only [← map_add, add_sub_cancel] using x.add y) p)⟩⟩
    short := by
      filter_upwards [deep.2, le ((Z j).means_short wide.1)] with W x y
      exact ⟨y.trans (by grw [wide.2]), fun i m => x.2 _ ⟨i, m, rfl⟩⟩
    kills k := by
      obtain ⟨c, all⟩ := e.kills j₀ j
      refine (eventually_ge_atTop (k * c)).mono fun κ big l i => eventually_means.2 (.of_forall fun m W => ?_)
      obtain ⟨ψ, x, y, a, less, kill⟩ := all l i
      replace big := (Nat.mul_le_mul_left k less).trans big
      rw [← add_sub_cancel ψ (v j + l • t.1 + _), σ.χ.map_add_eq_mul, ← SubmonoidClass.coe_pow, mul_pow, ← pow_mul_pow_sub _ big, Submonoid.coe_mul, Submonoid.coe_mul, RingHom.map_mul, RingHom.map_mul]
      exact fun _ m => (scalar x).kills kill W tame ((W.lat.mem_ring tame ((scalar x).pow _).acts).1 _ ((W.lat.mem_ring tame ((scalar y).pow κ).acts).1 _ m))
    cone k l := by
      obtain ⟨x, c, meet⟩ := e.clears j l
      generalize v j + l • t.1 = ψ at x meet
      intro t p ε ε0
      have t0 : (0 : ℝ) ≤ t := mod_cast p
      refine eventually_means.2 (((scalar (root x p)).kernel_pow (r := r) (D₀ := D₀) (s := 4) (c := ⌈((t + 1) * c : ℝ)⌉₊) (fun q a b => ?_) tame k 1 (half_pos ε0)).mono fun m h W => ?_)
      · replace meet := meet q a b; have pos := mul_nonneg c.cast_nonneg b.le
        refine le_trans (b := (t + 1) * (c * (Z j).z q)) ?_ (by grw [← mul_assoc, ← Nat.le_ceil])
        rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
        exact min_le_iff.2 ((min_le_iff.1 meet).imp (fun h => show t * val ψ q ≤ _ by grw [h]; linarith) fun h => by nlinarith)
      replace h := h W
      rw [pow_one] at h
      rw [congrFun (spaces_ops _ fun _ : Unit => W.lat.φ (σ.χ (t • ψ))) (), isoError_eq]
      have := FormsAsCovers.Summit.Far.Tiles.dim_map_add ((W.lat.pair tame).act (W.lat.φ (σ.χ (t • ψ)))) ⊤
      rw [Submodule.map_top, top_inf_eq, ← Lift.Worlds.rank_spaceMap] at this
      linarith! only [h, this, Lift.Worlds.len_toSpace (P := (W.lat.pair tame).space), (W.lat.pair tame).space.dim_top] }

end Side

variable {σ val} {b : Far.Scales.Band P'} {lineTestList : List (Far.Scales.LinePolynomialData d' b)} {x : Bool → Far.Scales.Point b} {u : ℕ → J → σ.Ω} {v : ℕ → E} {t : σ.Ω}

variable (lineTestList) in
def _root_.FormsAsCovers.Summit.Far.Lift.Worlds.Part.Matches (p : Lift.Worlds.Part 𝐀) (D : Lift.Support 𝐀) (x : Far.Scales.Point b) (α μ : ℝ) : Prop :=
  p.D = D ∧ ∀ (V : Values) Q, Lies x.core Q → p.t V Q = α * x.value lineTestList Q - μ * lean D.h Q

theorem _root_.FormsAsCovers.Summit.Far.Lift.Support.Cuts.isTest {D : Lift.Support 𝐀} {x : Far.Scales.Point b} {V : Values} {B α μ} (cuts : D.Cuts x.core) (works : x.Works V.R X'.self.all H' lineTestList)
    (broad : Far.Scales.IsBroad lineTestList X'.self.all B D.h) (light : huge d' * (|α| * (Far.Scales.localNorm lineTestList / B ^ lineTestList.length) + |μ| * huge d') ≤ 1) :
    D.IsTest (R := V.R) fun Q => α * x.value lineTestList Q - μ * lean D.h Q :=
  D.isTest_tilt (fun _ _ _ e x y z => works.add e (cuts.has.1 x) (cuts.has.1 y) (cuts.has.1 z)) (fun Q k => by
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos (one_pos.trans_le broad.one_le) _)]; exact works.le broad (cuts.has.1 k)) light

set_option maxHeartbeats 1600000 in
theorem HasLands.areTied {A : ℝ} {C : ℝ≥0} (lands : HasLands ι d d' N A) (A1 : 1 ≤ A) (far : d' + 1 ≤ N ∧ (numbers d').b ≤ N) {z : Sizes d d' (Fintype.card ι)}
    (ρ : Ray N deg (L.fits.mid L.h) F) (late : ∀ᶠ n in atTop, L.Late z n) (wide : 3 * (N + 2) ≤ 16 * (z.M : ℕ)) (sec : σ.HasOrders (S := S) val)
    (top : ∃ a : ℕ, ∀ p, Far.Scales.top lineTestList p ≤ a * L.fits.ends.1 p) (fibre : ∃ a : ℕ, IsConvex ((a : ℝ) • (-σ.ord t ⊔ 0) - b.z)) {B : ℕ → ℝ} {j₀}
    (broad : ∀ᶠ n in atTop, Far.Scales.IsBroad lineTestList X'.self.all (B n) (L.pol n))
    (agrees : ∀ᶠ n in atTop, ∀ w > 0, ∀ᶠ j in atTop, Far.Scales.Agrees lineTestList x (fun l i => σ.ord (Far.Scales.deeper (u j) j₀ t l i).1) (some j₀) (B n) w H')
    (under : σ.ord t ∈ Deg H' ∧ σ.ord t ⊔ 0 ∈ Deg H') {core : Bool → P' → ℝ}
    (inside : ∀ e (V : Values) (Q : (X'.self.all.axes H').Mod V.R), Lies (core e) Q → Lies b.V Q → Lies (x e).core Q)
    {R : ℕ → Boxes.Reference S r D₀} {Z : ∀ j, Boxes.Cross S (g j)} (e₀ : Side N L σ val (core false) (R · |>.cross) u v t) (e : Side N L σ val (core true) Z u v t)
    {κ Y : Type} [Fintype κ] {p₀ p : ℕ → κ → Lift.Worlds.Part 𝐀} (parts : ∀ᶠ n in atTop, ∀ c, ∃ α μ,
      huge d' * (|α| * (Far.Scales.localNorm lineTestList / B n ^ lineTestList.length) + |μ| * huge d') ≤ 1 ∧
        (p₀ n c).Matches lineTestList (e₀.support n) (x false) α μ ∧ (p n c).Matches lineTestList (e.support n) (x true) α μ)
    (big : 10 * (Fintype.card κ * huge d') * (Fintype.card κ * huge d' + 3) ≤ C) (w : κ → Y → ℤ) :
    Boxes.AreTied C R Z F.ring (fun n j => ρ.arrows z n (σ.value (R j).cross.degrees)) (fun n j => ρ.arrows z n (σ.value (Z j).degrees))
      (fun n => Lift.Worlds.ruleOf (p₀ n) w) fun n => Lift.Worlds.ruleOf (p n) w := by
  intro η η0
  obtain ⟨a, a0, first, second⟩ : ∃ a ≥ (0 : ℝ), (∀ j, (R j).cross.width ∈ Set.Icc 0 a) ∧ ∀ j, (Z j).width ∈ Set.Icc 0 a := let ⟨⟨a, x⟩, b, y⟩ := And.intro e₀.width e.width
    ⟨a ⊔ b, le_sup_of_le_left ((x 0).1.trans (x 0).2), (x · |>.imp_right le_sup_of_le_left), (y · |>.imp_right le_sup_of_le_right)⟩
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt η0 (2 * C * A)
  have hp := huge_pos (r := d')
  have small : Tendsto (fun n => (12 * 2 ^ n : ℝ) / (z.period n : ℕ)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop (12 / (16 * (z.M : ℕ)))).congr fun n => by
      rw [z.cast_period, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp
  filter_upwards [late, broad, agrees, parts, (small.mul_const (4 * (a + 1))).eventually_le_const (u := ε) (by simpa)] with n late broad agrees parts small
  choose α μ light parts using parts
  obtain ⟨δ, δ0, close⟩ := exists_pos_mul_lt (show 0 < min (huge d')⁻¹ ((12 * 2 ^ n : ℝ) / (z.period n : ℕ)) by positivity) (∑ c, |α c|)
  filter_upwards [agrees δ δ0] with j agrees t₀ t₁
  have long := late.isLong (n := N) (T := z.period n) (by rw [z.cast_period, ← mul_assoc, mul_comm _ (3 : ℝ)]; gcongr ?_ * _; exact mod_cast wide)
  let cells (i) : Cells N σ (L.pol n) (4 * (a + 1)) (core i) (Far.Scales.deeper (u j) j₀ t) (fun l => v j + l • t.1) t :=
    i.rec (e₀.cells (r := r) (D₀ := D₀) j₀ sec n j (first j) t₀) (e.cells (r := r) (D₀ := D₀) j₀ sec n j (second j) t₁)
  filter_upwards [lands.eventually_bonds (F := F) A1 far (ρ.level F.isRing.tame n) long (by positivity) ε0 (by positivity)
    (fun p => le_add_of_nonneg_of_le (L.nonneg p) (le_mul_of_one_le_left (L.ends_nonneg p) (one_le_pow₀ (by norm_num)))) top fibre broad agrees under inside cells] with k ⟨𝓐, bounded, same, bonds⟩
  refine ⟨𝓐, bounded, same, ?_⟩
  filter_upwards [Side.eventually_means.1 bonds.choose_spec.1] with l x
  filter_upwards [Side.eventually_means.1 bonds.choose_spec.2] with m y W₀ W
  have less c := (mul_le_mul_of_nonneg_right (single_le_sum (f := (|α ·|)) (by simp) (mem_univ c)) δ0.le).trans close.le
  have ties := Lift.Wider.global_rule_gauges_of_bonds w Lift.Wider.one_le_huge (f := (p₀ n · |>.family)) (f' := (p n · |>.family)) (by positivity) fun c =>
    y W _ (x W₀) (cond · (p n c) (p₀ n c)) (Bool.forall_bool.2 (parts c)) (light c) (less c)
  intro G V m T Y U U' Γ γ s v v' pos p q a b sub tie
  have γ0 : 0 ≤ γ := le_trans ENNReal.toReal_nonneg tie.1.1
  obtain ⟨V, U, U', Γ, a, b, c, d, tie⟩ := ties v v' pos p q a b sub tie
  refine ⟨V, U, U', Γ, a, b, c, d, tie.mono le_rfl ?_⟩
  simp only [NNReal.coe_mk]
  grw [small, big]
  linear_combination s * tiny

end FormsAsCovers.Summit.Far.Line
