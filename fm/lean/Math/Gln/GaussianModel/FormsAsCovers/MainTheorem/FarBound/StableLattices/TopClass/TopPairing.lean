import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.ClassAndTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.WordLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Main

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

theorem isPolytope_poles {I : Type} [Fintype I] [Nonempty I] (μ : Torus E X) {Ω : Submodule ℚ E} (φ : I → Ω) : μ.IsPolytope (univ.inf' univ_nonempty (μ.ord <| φ ·))⁻ Ω :=
  ⟨Option I, inferInstance, inferInstance, Option.elim' 0 φ, funext fun p => eq_of_forall_ge_iff fun _ => by simp [Option.forall, negPart_def, neg_le, and_comm]⟩

open Lift in
theorem sum_six (S : Support 𝐀) (u test) {M} (far : (numbers d').N < M) {𝒱 : Values} (Y : (X'.self.all.axes H').Mod 𝒱.R) :
    ∑ i, ((charge S.h Y).re + (six S u test i).t 𝒱 Y) = ∑ j ∈ Ico 1 M, coefficient d' j * Y.obj.chi (j • S.h) := by
  have order := (numbers d').order
  simp only [coefficient, sum_mul]
  rw [sum_congr rfl fun j _ => sum_congr rfl fun (n : Fin (d' + 1)) m => congrArg (fun j : ℕ => 6 * ((numbers d').z n).re * Y.obj.chi (j • S.h)) (mem_filter.1 m).2.symm,
    sum_fiberwise_of_maps_to fun n _ => mem_Ico.2 (by omega)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, six, Pi.neg_apply, add_add_add_comm _ (u ..), add_neg_cancel, charge, Complex.re_sum, Complex.re_mul_ofReal, add_smul,
    mul_assoc, ← mul_sum, sum_const, card_univ, Fintype.card_fin]
  ring

theorem kills_less {P₀ : Type} {S : Boxes.Surface K Φ P₀} {g r D₀ i j m x} {Z : Boxes.Cross S g} {Y : Boxes.Sheet S r D₀} (h : Z.top Y 0 ≤ (Z.bot Y m m 0).comap (Y.φ x)) (a : i ≤ m)
    (c : j ≤ m) : Z.top Y 0 ≤ (Z.bot Y i j 0).comap (Y.φ x) := h.trans <| Submodule.comap_mono <|
  sup_le_sup (Z.hi_mono Y.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left Z.U_nonneg a) _)) (Z.hi_mono Y.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left Z.z_nonneg c) _))

variable [NeZero d] {L : Levels f.lines H H'} {W : Global.Walls f k} {I E' : Type} {Q : Set GaussianFoundations.Site}

section
variable [Algebra ℚ Φ] {F : Λ.Frame fun v w => sectionsOfDegree X H (centred N (L.fits.mid L.h) w - centred N (L.fits.mid L.h) v)} (σ : Scalars f E F.act) (T : Strip σ.Ω)
  (ρ : Ray N (centred N (L.fits.mid L.h)) (L.fits.mid L.h) F) (μ : Torus E X) {P₀ : Type} {S : Boxes.Surface K Φ P₀} {r : ℕ} {D₀ : S.Excess} (Z : Cone.Stage S r D₀)

structure Grounded : Prop where
  ord (φ : E) : σ.ord φ = μ.ord φ ∘ f.fst
  linear : ∀ φ ∈ σ.Ω, ∀ v w t, F.act v w (t * X.self.embed (μ.x φ)) = F.act v w t * σ.χ φ
  row : ∀ j : ℤ, |j| ≤ N → (ρ.row j).1 = j + N
  big : 0 < X.vol (L.fits.mid L.h)

variable (b) in
structure Follows {Ω : Submodule ℚ E} (T : Strip Ω) (ord : E →+ P' → ℝ) (χ : E → Φ) (j : ℕ) : Prop where
  narrow (m : ℕ) (φ : Ω) : -ord φ ≤ m • b.z → χ φ ∈ Z.ρ.cross.degrees.sec m
  contracted (m : ℕ) (φ : Ω) : -ord φ ≤ m • (T.core ord j)⁻ → χ φ ∈ Z.𝔠 ∧ χ φ ∈ Z.ρ.cross.degrees.sec m
  dead {m : ℕ} {t : ℚ} : m ≤ t → ∀ i (Y : Boxes.Sheet S r D₀), Z.ρ.cross.top Y 0 ≤ (Z.ρ.cross.bot Y m m 0).comap (Y.φ (χ (t • (T.cut j i).1)))

namespace Top
variable {σ T ρ μ Z} (x : Top N n w t a R B W σ T L) (h : Grounded σ ρ μ) (follows : Follows b Z T σ.ord (σ.χ · |>.1) (W.depth n)) (tame : Z.ρ.cross.degrees.IsTame F.ring)
  (cuts : T.Cuts σ.ord b.V b.z)

theorem exists_le : ∃ m : ℕ, x.g.1 ≤ ⌈a⌉₊ • b.z + m • (T.core σ.ord (W.depth n))⁻ + (N * x.m) • tips f := by
  obtain ⟨m, l⟩ := x.le
  simp only [fun i => (x.pencil i).poles] at l
  refine ⟨⌈(m + N * (Fintype.card ι * t) : ℝ)⌉₊, ?_⟩
  have := le_sup_right.trans b.eq.le; have := negPart_nonneg (T.core σ.ord (W.depth n))
  grw [l, T.walls_le f x.pos.1 x.m (W.depth n), ← Nat.cast_smul_eq_nsmul ℝ ⌈a⌉₊, ← Nat.cast_smul_eq_nsmul ℝ ⌈(_ + _ : ℝ)⌉₊, ← Nat.le_ceil, ← Nat.le_ceil]
  exact le_of_eq (by module)

include h cuts in
theorem old : b.z = (μ.ord T.ξ)⁻ ∘ f.fst ∧ T.core σ.ord n = T.core μ.ord n ∘ f.fst := ⟨by rw [cuts.fast, h.ord]; rfl, by ext; simp [Strip.core, h.ord]⟩

include h cuts in
theorem slope (e) : f.lines.slope (L.h + x.g).1 e ≤ 2 ^ n := by
  obtain ⟨m, l⟩ := x.exists_le
  refine (f.slope_le (g := L.h + (⌈a⌉₊ • (⟨b.z, x.mem.1⟩ : Deg H') + m • (⟨(T.core σ.ord (W.depth n))⁻, x.mem.2⟩ : Deg H') + (N * x.m) • L.fits.ends)) x.levels.ample.nef
    (add_le_add (le_refl L.h.1) (by rw [← Global.ends_eq L.fits] at l; exact l)) e).trans (le_of_eq_of_le ?_ (x.late e))
  have z : f.lines.slope b.z = 0 := (old (n := 0) h cuts).1 ▸ f.lines.slope_fst _
  have c : f.lines.slope (T.core σ.ord (W.depth n))⁻ = 0 := by rw [(old h cuts).2]; exact f.lines.slope_fst (T.core μ.ord _)⁻
  change f.lines.slope (L.h.1 + (⌈a⌉₊ • b.z + m • (T.core σ.ord (W.depth n))⁻ + (N * x.m) • L.fits.ends.1)) e = _
  simp only [map_add, map_nsmul, z, c, Global.ends_eq, Global.tips_eq, map_sum, show ∀ e, f.lines.slope (pole f.υ e) = _ from f.lines.slope_pole]; simp

include h follows cuts in
def isNarrow : Scalars.IsNarrow (F := F.chart tame) Z.𝔠 σ μ (L.fits.mid x.g) ⌈a⌉₊ := by
  have z : b.z ∘ f.lines.zero = (μ.ord T.ξ)⁻ := by rw [(old (n := 0) h cuts).1]; exact funext fun _ => congrArg _ (f.fst_pair ..)
  have c : (T.core σ.ord (W.depth n))⁻ ∘ f.lines.zero = (T.core μ.ord (W.depth n))⁻ := by rw [(old h cuts).2]; exact funext fun _ => congrArg (T.core μ.ord _)⁻ (f.fst_pair ..)
  refine ⟨⌈a⌉₊ • L.fits.mid ⟨_, x.mem.1⟩, x.exists_le.choose • L.fits.mid ⟨_, x.mem.2⟩, ⟨.nsmul (A := b.z ∘ f.lines.zero) _ ?_, .nsmul (A := _ ∘ f.lines.zero) _ (c ▸ isPolytope_poles μ _)⟩,
    ⟨nsmul_nonneg (fun _ => cuts.nonneg _) _, nsmul_nonneg (fun _ => le_max_right ..) _⟩, fun p => (x.exists_le.choose_spec _).trans_eq (add_eq_left.2 (by simp [tips, f.υ_pair])), h.linear,
    fun j φ m => follows.narrow _ ⟨φ, m.1⟩ ?_, fun j => ⟨j * x.exists_le.choose, fun φ m => follows.contracted _ ⟨φ, m.1⟩ ?_⟩⟩
  · simpa only [z, inf'_const] using isPolytope_poles μ fun _ : Unit => T.ξ
  · replace m : -μ.ord φ ≤ j • ⌈a⌉₊ • b.z ∘ f.lines.zero := m.2
    dsimp only; rw [h.ord, (old (n := 0) h cuts).1, mul_smul, ← z]; exact fun p => m (f.fst p)
  replace m : -μ.ord φ ≤ j • x.exists_le.choose • (T.core σ.ord (W.depth n))⁻ ∘ f.lines.zero := m.2
  dsimp only; generalize x.exists_le.choose = i at m
  rw [h.ord, mul_smul, show (T.core σ.ord (W.depth n))⁻ = ((T.core σ.ord (W.depth n))⁻ ∘ f.lines.zero) ∘ f.fst by rw [c, (old h cuts).2]; rfl]; exact fun p => m (f.fst p)

include follows in
theorem root_mem (i) : (σ.χ (x.root i)).1 ∈ Z.𝔠 ∧ σ.IsRegular Z.ρ.cross.degrees (x.root i) := (follows.contracted 1 (x.root i) fun p => by
  have l : -σ.ord (T.cut (W.depth n) i) p ≤ (T.core σ.ord (W.depth n))⁻ p := (neg_le_neg (Strip.core_le i p)).trans (le_max_left ..)
  simpa [σ.ord_smul] using (mul_le_mul_of_nonneg_left l (inv_nonneg.2 x.cls.k.cast_nonneg)).trans (mul_le_of_le_one_left (le_max_right ..) x.cls.k.cast_inv_le_one)).imp_right (⟨_, ·⟩)

include follows in
theorem regular (q) : (x.value q).1 ∈ Z.𝔠 ∧ ∃ c, (x.value q).1 ∈ Z.ρ.cross.degrees.sec c := x.value_mem (𝓒 := {y | y ∈ Z.𝔠 ∧ ∃ c, y ∈ Z.ρ.cross.degrees.sec c})
  ⟨⟨zero_mem _, 0, by simpa using Z.ρ.cross.degrees.const 0 0⟩, one_mem _, 0, by simpa using Z.ρ.cross.degrees.const 0 1⟩ (x.root_mem follows) q

abbrev ray := (x.isNarrow h follows tame cuts).ray (F := F.chart tame) { ρ with } h.row h.big x.pos.2 n

def letters (p : ℕ+) (far : (numbers d').b ≤ N) {low : Words.Letters (Lift.Sym 𝐀) I E' Z.ρ.cross.degrees Q} (keeps : low.KeepRows F) :
    Words.Letters (Lift.Sym 𝐀) I E' Z.ρ.cross.degrees Q :=
  (x.isNarrow h follows tame cuts).letters (F := F.chart tame) { ρ with } h.row h.big x.pos.2 n p far (x.regular follows · |>.2) (low := low) { keeps with }

theorem arrow_mem (p far) {low : Words.Letters (Lift.Sym 𝐀) I E' Z.ρ.cross.degrees Q} (keeps : low.KeepRows F) (s) : letI G := x.letters h follows tame cuts p far keeps
    G.arrow s ∈ G.ring ∨ G.arrow s ∈ Z.𝔠 := ((x.ray h follows tame cuts).arrow_cases (T := p) (ξ := x.value) (by have := (numbers d').wide; omega) s).imp
  (fun ⟨_, _, _, m, e⟩ => Set.mem_of_eq_of_mem e (((x.isNarrow h follows tame cuts).widens (F := F.chart tame) { ρ with } h.row h.big x.pos.2).frame.mem m))
  fun ⟨q, e⟩ => Set.mem_of_eq_of_mem (s := Z.𝔠) e (x.regular follows q).1

theorem areCharts {𝓒 𝓓 : Set Φ} (mem : ∀ q, (x.value q).1 ∈ 𝓒) (dead : (σ.χ (t • T.y.1)).1 ∈ 𝓒 ∩ 𝓓) {Λ' : Degrees K Φ} {deg : Fin (4 * N + 1) → Deg H}
    {F' : Λ'.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (same : F'.act = F.act) : Wide.AreCharts N L.fits x.support.h F' (.range x.killer) x.support.charts x.value 𝓒 𝓓 := by
  refine ⟨?_, fun m => ⟨mem _, ?_⟩, Set.forall_mem_range.2 fun i => by simpa only [Wide.ActsByAnnihilator, same] using (x.isWall i).dead (k := L.fits) dead⟩
  · rintro _ (⟨_, m, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨j, rfl⟩ := x.cls.charts.le m; exact x.small (x.cls.small j)
    rw [(x.wall j).1.deg]; exact x.narrow j
  obtain ⟨θ, -, is, -, e⟩ := x.value_eq m
  rw [e, same]; exact σ.ratio_of_is is

theorem has_inside {𝓓 : Set Φ} (nil : ∀ i, ∃ j : ℕ, (σ.χ (x.root i)).1 ^ j ∈ 𝓓) {𝒱 : Values} {Y : (X'.self.all.axes H').Mod 𝒱.R}
    (inside : Wide.IsInside (.range x.killer) x.support.charts x.value 𝓓 Y) : x.support.Has Y :=
  x.has_iff.2 ⟨x.cls.lies fun i _ => (nil i).imp fun j m => inside.nil (x.cls.charts.ge ⟨i, rfl⟩) (by
    rwa [show x.value (x.cls.frac i) = _ from (if_pos (x.cls.charts.ge ⟨i, rfl⟩)).trans (σ.represents_fraction_of_n_eq_two (x.cls.pencil i).two (x.cls.pencil i).is)]), fun i => inside.kill _ ⟨i, rfl⟩⟩

end Top
end

open Wild.Base (surface Fn ConstantUltraPower)

variable {P₀ : Type} [Graph.Meets 1 P₀] {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {val : E →+ P₀ → ℝ} {p : Bool → Far.Scales.Point b} {U : Line.Widths ι d d'}
  {Λ₀ : Degrees (ConstantUltraPower Y) (Fn Y)} {F : Λ₀.Frame fun v w => sectionsOfDegree X H (centred U.N (L.fits.mid L.h) w - centred U.N (L.fits.mid L.h) v)} {σ : Scalars f E F.act} {T : Strip σ.Ω}
  {ρ : Ray U.N (centred U.N (L.fits.mid L.h)) (L.fits.mid L.h) F} {r : PrimeToPointPath Y σ.Ω σ.ord val p} {κ : ℝ≥0}

def AreSmallForHalfPolarisation (c : r.Classes U L σ) : Prop := ∀ i, Dom 𝐀 ((U.N : ℝ)⁻¹ • (2⁻¹ : ℝ) • L.h) ((c false).frac i).1.u.g

theorem exists_halved (fine : r.Fine k κ H') (moves : Rate.Moves (X'.self.all.deg H') .univ) : ∃ c : r.Classes U L σ, AreSmallForHalfPolarisation c := by
  have : 0 < U.N := by have := U.far; omega
  have c (e) := (fine.classes e (δ := (U.N : ℝ)⁻¹ * 2⁻¹) moves (fun i j _ => σ.isMonomial_roots (r.φ e) i j) L.ample (by positivity)).some
  exact ⟨fun e => { c e with small := fun j => ((c e).small j).of_le L.ample.nef (mul_le_of_le_one_right (by simp) (by norm_num)) }, fun i => by rw [smul_smul]; exact (c false).small i⟩

variable (r) in
structure StartsFinite : Prop where
  finite : ∃ C x y, p false = .finite C x y
  leg : ∃ i, ∃ m : ℕ, b.z ≤ m • (σ.ord (r.φ false i))⁻

set_option maxHeartbeats 2400000 in
theorem Top.exists_pairing [Algebra ℚ (Fn Y)] {dim D₀ μ} {Z : Cone.Stage (surface Y ⊤) dim D₀} {s o : ℕ} (x : Top U.N n w t a R B W σ T L)
    (h : Grounded σ ρ μ) (follows : Follows b Z T σ.ord (σ.χ · |>.1) (W.depth n)) (tame) (cuts : T.Cuts σ.ord b.V b.z) (fine : r.Fine k κ H') (finite : StartsFinite r)
    {c : r.Classes U L σ} (halved : AreSmallForHalfPolarisation c) (regular : ∀ i, σ.IsRegular Z.ρ.cross.degrees (((c false).k : ℚ)⁻¹ • r.φ false i : σ.Ω))
    (nil : Z.ρ.cross.Kills dim D₀ (c.nil false)) (late : L.Late U.z n) (deep : relativeErrorConstant ι (Fin 3 × Bool) d' U.N U.M (Lift.coefficient d') ≤ 2 ^ n)
    (window : s ^ 20 * (4 * U.N * ⌈a⌉₊) ≤ o ∧ (s ^ 6 * (o + 1) : ℕ) ≤ t) {low : Words.Letters (Lift.Sym 𝐀) I E' Z.ρ.cross.degrees Q} (keeps : low.KeepRows F)
    (arrows : low.arrow = ρ.arrows U.z n (σ.value Z.ρ.cross.degrees)) {α β}
    (light : huge d' * (|α| * (B / (4 ^ n) ^ Fintype.card ι * cost d' 1) + |β| * huge d') ≤ 1)
    (u : ∀ V : Values, (X'.self.all.axes H').Mod V.R → ℝ) (test : ∀ V, ((c false).D.raise (L.pol n) (c.le false n)).IsTest (u V))
    (same : ∀ V M, Far.Scales.Lies (p false).core M → u V M = α * (p false).value k M - β * Lift.lean (L.pol n) M) :
    ∃ π : Line.Pairing (Fin 3 × Bool) I E' U.N U.M L.fits Z.ρ.cross.degrees Q (Lift.coefficient d') (ρ.const (Fin 3 × Bool) U.M U.z (Lift.coefficient d'))
      (relativeErrorConstant ι (Fin 3 × Bool) d' U.N U.M (Lift.coefficient d') / 2 ^ n), letI top := x.letters h follows tame cuts (U.z.period n) U.le.1.2 keeps
      (∀ {Γ} (v : _ → Γ → ℤ), π.low = low ∧ π.near = Lift.sixPartsOrZero ((c false).D.raise (L.pol n) (c.le false n)) ![u, 0, 0] ∧ π.top = top ∧
        Lift.Worlds.ruleOf π.far v = Lift.Worlds.ruleOf (x.parts α β) v ∧ (∀ q, (π.ξ' q).1 ∈ Z.𝔠) ∧ Z.Serves low top π.𝓓 s o) ∧ π.far = x.parts α β ∧
      ∀ {𝓒 𝓓}, (∀ y ∈ Z.𝔠, y ∈ Submonoid.center (Fn Y) → y ∈ 𝓒) → (σ.χ (t • T.y.1)).1 ∈ 𝓓 → (∀ i, ∃ j : ℕ, (σ.χ (x.root i)).1 ^ j ∈ 𝓓) → π.IsGlobal 𝓒 𝓓 := by
  obtain ⟨m, side⟩ : ∃ m, s ^ 6 * (o + 1) = m := ⟨_, rfl⟩
  let 𝓓 := {y ∈ Submonoid.center (Fn Y) | ∀ M : Boxes.Sheet _ dim D₀, Z.ρ.cross.top M 0 ≤ (Z.ρ.cross.bot M m m 0).comap (M.φ y)}
  have wall := follows.contracted ⌈(t : ℝ)⌉₊ (t • T.y) fun q => by
    have l : -σ.ord T.y q ≤ (T.core σ.ord (W.depth n))⁻ q := (neg_le_neg (Strip.core_le (.inl false) q)).trans (le_max_left ..)
    simpa [σ.ord_smul] using mul_le_mul_of_nonneg (Nat.le_ceil (t : ℝ)) l (mod_cast x.pos.1) (le_max_right ..)
  have dead : (σ.χ (t • T.y.1)).1 ∈ regulars Z.ρ.cross.degrees ∩ 𝓓 := ⟨⟨Subtype.prop _, _, wall.2⟩, Subtype.prop _, follows.dead (side ▸ window.2) (.inl false)⟩
  let G := x.cls.global (F := F.chart tame) σ (D := Z.ρ.cross.degrees) (𝓓 := 𝓓) (g := L.pol n + x.g) x.big.1 (x.cls.eq.symm ▸ x.above) (x.root_mem follows · |>.2) (fun i _ => ⟨m * x.cls.k, pow_mem (Subtype.prop _) _, by
    rw [← SubmonoidClass.coe_pow, ← σ.χ.map_nsmul_eq_pow, Submodule.coe_smul, ← smul_assoc]; exact follows.dead (by simp [x.cls.pos.ne']) i⟩) x.wall (⟨_, x.isWall ·, dead⟩) x.narrow
  have first := Lift.sixPartsOrZero_eq ((c false).D.raise (L.pol n) (c.le false n)) ![u, 0, 0] fun | 0 => test | 1 | 2 => fun _ => Lift.Support.isTest_zero _
  have second := Lift.sixPartsOrZero_eq x.support ![x.test α β, 0, 0] fun | 0 => x.isTest light | 1 | 2 => fun _ => Lift.Support.isTest_zero _
  have parts (i) : (Lift.sixPartsOrZero ((c false).D.raise (L.pol n) (c.le false n)) ![u, 0, 0] i).D.charts = (c false).D.charts ∧ (x.parts α β i).D = G.S := by
    obtain ⟨_, _ | _⟩ := i <;> exact ⟨rfl, rfl⟩
  let _ := @Fintype.ofFinite _ (r.finite false)
  have all := exists_global (F := F.chart tame) (𝔠 := Z.𝔠) (M := U.M) (g := x.g) (u := 0) σ { ρ with } μ (c false) G
    (near := Lift.sixPartsOrZero ((c false).D.raise (L.pol n) (c.le false n)) ![u, 0, 0]) (far := x.parts α β) ⟨U.far.1, U.far.2.1, x.big.1, U.le.2⟩ late deep rfl
    x.levels.ample (x.slope h cuts) ⟨x.pos.2, ?flat⟩ (x.small <| halved ·) regular (fun _ => And.left)
    (fun i k => (nil _ ⟨i, k, rfl⟩ m m).imp fun _ l => ⟨pow_mem (Subtype.prop _) _, (l · 0 (zero_mem _))⟩) parts
    ((c false).sums (c.le false n) _ _ U.far.1 le_rfl) ⟨⟨le_rfl, (inv_pos.2 Lift.huge_pos).le⟩, by simp⟩ ?close (x.isNarrow h follows tame cuts) h.row h.big (ξ := x.value)
    (x.regular follows · |>.2) ?same (low := low) { keeps with } arrows U.le.1.2
  case flat =>
    have poles {I C h δ} [Fintype I] {u : I → _} {y s} (c : Lift.PointClass X'.self.all C (H := H') h u y s δ) (i) : (u i)⁻ ≤ c.k • ∑ j, (c.frac j).1.u.g.1 := by
      grw [← single_le_sum (fun j _ => (c.pencil j).is.1) (mem_univ i), (c.pencil i).poles]
      exact le_of_eq (funext fun _ => by simp [mul_max_of_nonneg, c.pos.ne', negPart_def])
    obtain ⟨⟨j, l⟩, i, m, leg⟩ := And.intro x.le finite.leg
    have z₁ := sum_nonneg (s := univ) fun j _ => ((c false).pencil j).is.1; have z₂ := sum_nonneg (s := univ) fun j _ => (x.cls.pencil j).is.1
    have z₃ := sum_nonneg (s := univ) fun j _ => (x.pencil j).is.1; have : 0 ≤ b.z := cuts.nonneg
    have core : (T.core σ.ord (W.depth n))⁻ ≤ _ := sup_le (neg_le.2 (le_inf' _ _ fun i _ => neg_le.1 (le_sup_left.trans (poles x.cls i)))) (nsmul_nonneg z₂ _)
    refine ⟨⌈a⌉₊ * (m * (c false).k) + j * x.cls.k + U.N, ?_⟩
    grw [l, Nat.le_ceil a, Nat.cast_smul_eq_nsmul, leg, poles (c false) i, core, Fintype.sum_sum_type (α₁ := r.I false), Fintype.sum_sum_type (α₁ := G.J), add_assoc]
    simp only [smul_add, smul_smul]
    exact add_le_add (nsmul_le_nsmul_left z₁ (by omega)) (add_le_add (nsmul_le_nsmul_left z₂ (by omega)) (nsmul_le_nsmul_left z₃ (by omega)))
  case close =>
    have key (V : Values) (M : (X'.self.all.axes H').Mod V.R) (near : ((c false).D.raise (L.pol n) (c.le false n)).Has M) (far : x.support.Has M)
        (e : Lift.charge x.support.h M = Lift.charge (L.pol n) M) : u V M = x.test α β V M := by
      have on : Far.Scales.Lies (p false).core M := r.ends.1 ▸ (((c false).cuts.raise (c.le false n)).has.1 near).both ((x.has_iff.1 far).1.mono fun _ l => (cuts.inside l).2.1)
        fine.parts.1 fine.parts.2.1 (r.ends.1 ▸ fine.parts.2.2)
      have glued := (fine.works false X'.self.all V).glued; have mem := fine.parts.2.2
      rw [same V M on, Top.test, Lift.lean, Lift.lean, e]
      obtain ⟨C, _, apart, eq⟩ := finite.finite
      rw [eq] at on glued mem ⊢
      rw [← x.finite glued (on.off mem x.mem.1 cuts.nonneg (apart · · |>.1)) (x.on far)]; rfl
    rw [Top.parts, first, second]
    rintro ⟨i, _ | _⟩ V M near far e <;> fin_cases i <;> simp [Lift.six, key V M near far e]
  case same =>
    intro q m
    obtain ⟨θ, -, -, names, e⟩ := x.value_eq m
    exact e.trans (names.value (e ▸ (x.regular follows q).2 : ∃ c, (σ.χ θ).1 ∈ _)).symm
  obtain ⟨π, e₁, e₂, e₃, e₄, e₅, e₆, e₇, ext⟩ := all
  refine ⟨π, fun v => ⟨e₁, e₃, e₂, by rw [e₄], e₆ ▸ (x.regular follows · |>.1), ⟨_, window.1, by rwa [e₂] at ext⟩,
    fun y i M _ l _ k => kills_less ((e₅.le i).2 M) (side ▸ l) (side ▸ k)⟩, e₄, fun {𝓒 𝓓} sub kills nil => ?_⟩
  have each (i) : (π.far i).D = x.support := by rw [e₄]; exact Lift.six_D _ _ _ i
  have charts : π.charts = x.support.charts := by simp only [Line.Pairing.charts, each, Set.iUnion_const]
  have mem (q) := sub _ (x.regular follows q).1 (x.value q).2
  have deg : π.h' = x.support.h := by rw [← π.far_eq (0, true), each]
  refine ⟨fun _ => e₆ ▸ mem _, fun inv dies walls i => ?_, fun has => ?_⟩
  · rw [charts] at inv dies; rw [e₆] at dies; rw [e₇, deg] at walls; rw [each]
    have kill (j) := walls ((x.isWall j).dead ⟨sub _ wall.1 (Subtype.prop _), kills⟩) (((x.wall j).1.deg _).symm ▸ x.narrow j)
    exact x.has_inside nil { inv, nil := @dies, kill := Set.forall_mem_range.2 kill }
  rw [e₄, deg]; exact sum_six _ _ _ U.far.1 _

end FormsAsCovers.Summit.Far.Steady
