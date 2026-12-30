import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.BandProportion
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.BoundedFlags
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.Parts

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {η η' κ R R' ε ε' M : ℝ} {X Y : L.Sub Unit} {U : Set Z}
  {V V' y : L.SubspaceFlag} {F F' : Z → L.SubspaceFlag}

structure Band (S : Scene L Z) where
  w : ℕ
  (θ h ξ : ℝ)
  wide : Wide S w θ h

namespace Band
variable (B : Band S)

abbrev K (U : Set Z) : L.Sub Unit := S.c.kernel B.w (constIndicatorProfile B.h U)

abbrev on (U : Set Z) (V : L.SubspaceFlag) : GaussianFoundations.Flag (Jets (B.K U)) := V.map (jet (B.K U))

abbrev cylinderFlag (U : Set Z) (F : Z → L.SubspaceFlag) : GaussianFoundations.Flag (Jets (B.K U)) := cellFlag (S.c.kernel B.w) (constIndicatorProfile B.h U) F

structure Good (η : ℝ) (X : L.Sub Unit) : Prop where
  le : B.θ ≤ η
  slim : S.IsThinBoundedSubbundle B.w η (η * (B.h * exp B.ξ)) X

structure Tight (η R : ℝ) (V : L.SubspaceFlag) : Prop where
  one_le : 1 ≤ R
  upto : Upto R V
  good (τ) : B.Good η (V τ)

structure Follows (η R ε : ℝ) (V : L.SubspaceFlag) (F : Z → L.SubspaceFlag) : Prop extends B.Tight η R V where
  cells : CellIn S.InGaussianSubspaces F
  valuesBounded (z) : Upto R (F z)
  near : OnParts B.ξ (fun U => dist (B.on U V) (B.cylinderFlag U F)) ε

theorem w_pos : 0 < B.w := mod_cast B.wide.pos.trans B.wide.lt

theorem mass_pos (u : Part B.ξ U) : 0 < mass (constIndicatorProfile B.h U) := u.mass_eq _ ▸ mul_pos B.wide.pos u.pos

theorem fibred (u : Part B.ξ U) : Fibred (S.c.kernel B.w) (constIndicatorProfile B.h U) B.w S.InGaussianSubspaces :=
  Thick.fibred S (u.profile B.wide.pos.le) (u.mass_eq _ ▸ (mul_le_of_le_one_right B.wide.pos.le u.le_one).trans_lt B.wide.lt)

theorem rk_top (u : Part B.ξ U) : rk (⊤ : Jets (B.K U)) = 1 := (B.fibred u).rk_jets_top (B.mass_pos u)

theorem _root_.FiniteCoverTheory.Converse.Thick.lack_eq {w : ℕ} {φ} (f : Fibred (S.c.kernel w) φ w S.InGaussianSubspaces) (ρ X) :
    lack S w ρ X φ = mass φ * (ρ - sh (S.c.kernel w φ) X) := by
  have := f.pos
  rw [lack, ← corank_mul_share, f.jetCorank_eq_mass_div₂]; field_simp

variable {B}

theorem good_const (c : S.ConstW X) (l : B.θ ≤ η) : B.Good η X :=
  have ⟨p, _⟩ := And.intro (B.wide.error_pos.trans_le l) B.wide.pos
  ⟨l, (slim_zero_of_const c _).mono p.le (by positivity)⟩

namespace Good
variable (g : B.Good η X)
include g

theorem pos : 0 < η := B.wide.error_pos.trans_le g.le

theorem mono (l : η ≤ η') : B.Good η' X := ⟨g.le.trans l, g.slim.mono l (by have := B.wide.pos; gcongr)⟩

theorem sup [S.Spreading] (k : B.Good η' Y) : B.Good (η + η') (X ⊔ Y) :=
  ⟨le_add_of_le_of_nonneg g.le k.pos.le, add_mul η η' _ ▸ Scene.Spreading.sup B.w_pos g.slim k.slim⟩

theorem inf [S.Spreading] (k : B.Good η' Y) : B.Good (η + η') (X ⊓ Y) :=
  ⟨le_add_of_le_of_nonneg g.le k.pos.le, add_mul η η' _ ▸ Scene.Spreading.inf B.w_pos g.slim k.slim⟩

theorem sh_le (u : Part B.ξ U) : sh (B.K U) X ≤ rk X + η := by
  have := lack_nonneg B.w_pos g.pos.le g.slim _ (u.profile B.wide.pos.le).profile
  rwa [lack_eq (B.fibred u), mul_nonneg_iff_of_pos_left (B.mass_pos u), sub_nonneg] at this

theorem le_sh (l : Y ≤ X) (e : B.w * exc X Y ≤ κ * B.h) : OnParts B.ξ (fun U => rk X + η - sh (B.K U) Y) (20 * η + κ) := fun I s U d u => by
  have a := sum_lack_le (fun φ p => (lack_nonneg B.w_pos g.pos.le g.slim φ p).trans (lack_anti l)) (isOpen_bar B.wide.pos.le B.ξ (B.ξ + 1)).profile
    (fun i m => (u i m).isOpen.measurableSet) d
  refine le_of_mul_le_mul_left (le_trans ?_ (a.trans ?_)) B.wide.pos
  · rw [Finset.mul_sum]; gcongr with i m
    rw [indicator_bar (u i m).subset, lack_eq (B.fibred (u i m)), (u i m).mass_eq, mul_assoc]
  · have b := B.wide.lack_le g.le g.slim
    unfold lack at b ⊢; grw [excess_triangle₄ X Y] at b; linarith

theorem share : OnParts B.ξ (fun U => |sh (B.K U) X - rk X|) (21 * η) :=
  ((g.le_sh (κ := 0) le_rfl (by simp)).add (.const Z B.ξ g.pos.le)).mono (by linarith) fun U u =>
    abs_le.2 (by constructor <;> linarith [g.sh_le u, g.pos])

theorem onParts_excess_jet_le {N : Z → L.Sub Unit} (n : Stepwise N) (p : ∀ z, S.InGaussianSubspaces (N z))
    (e : B.w * exc X (cellwise (S.c.kernel B.w) (bar Z B.h B.ξ (B.ξ + 1)) N) ≤ η * B.h) :
    OnParts B.ξ (fun U => exc (jet (B.K U) X) (jet (B.K U) (cellwise (S.c.kernel B.w) (constIndicatorProfile B.h U) N))) (21 * η) := by
  have f := Thick.fibred S (w := B.w) (isOpen_bar B.wide.pos.le B.ξ (B.ξ + 1)) (by simpa [mass_bar] using B.wide.lt)
  refine (g.le_sh (κ := η) (inf_le_left (b := cellwise (S.c.kernel B.w) (bar Z B.h B.ξ (B.ξ + 1)) N)) (by simpa [excess_eq_rank_sub_rank_inf₂] using e)).mono
    (by linarith) fun U u => ?_
  have r := f.cellwise_restrict n p u.isOpen
  rw [indicator_bar u.subset] at r
  grw [← g.sh_le u, ← rk_jet, ← rk_jet, ← excess_of_ge₂ ((jet _).mono inf_le_left), r]
  exact excess_mono₃ le_rfl ((jet _).mono (inf_le_right.trans le_sup_left))

end Good

theorem tight_const (c : y.In S.ConstW) (s : Upto R y) (r : 1 ≤ R) (l : B.θ ≤ η) : B.Tight η R y := ⟨r, s, fun τ => good_const (c τ) l⟩

namespace Tight
variable (t : B.Tight η R V)
include t

theorem pos : 0 < R := one_pos.trans_le t.one_le

theorem mono (l : η ≤ η') (k : R ≤ R') : B.Tight η' R' V := ⟨t.one_le.trans k, upto_mono t.upto k, fun τ => (t.good τ).mono l⟩

theorem upto_on (U) : Upto R (B.on U V) := LawSupportedIn.map _ t.upto

theorem mean : OnParts B.ξ (fun U => |(B.on U V).mean - V.mean|) (42 * R * η) :=
  (OnParts.abs_integral (levels R) fun τ => (t.good τ).share).mono (by rw [levels_univ t.pos.le]; linarith) fun U u => by
    simp [mean_sub (B.rk_top u) (by simp) (t.upto_on U) t.upto]

theorem pair [S.Spreading] (t' : B.Tight η R V') : OnParts B.ξ (fun U => |pair (B.on U V) (B.on U V') - pair V V'|) (336 * R ^ 2 * η) := by
  have r := t.pos
  have a (q : ℝ × ℝ) : OnParts B.ξ (fun U => |exc (V q.1) (V' q.2) - exc (B.on U V q.1) (B.on U V' q.2)|) (63 * η) :=
    (((t.good q.1).sup (t'.good q.2)).share.add (t'.good q.2).share).mono (by linarith) fun U _ => by
      simp only [exc, Flag.map_apply, ← jet_sup, rk_jet]; grind
  refine (((t.mean.add t'.mean).mul R).add (.abs_integral ((levels R).prod (levels R)) a)).mono (by rw [levels_prod r.le]; linarith) fun U u => ?_
  grw [pair_sub (B.rk_top u) (by simp) (t.upto_on U) (t'.upto_on U) t.upto t'.upto, abs_add_three, abs_mul, abs_mul, abs_of_pos r, abs_sub_comm V'.mean, mul_add]

end Tight

theorem follows_const (c : y.In S.ConstW) (s : Upto R y) (r : 1 ≤ R) (l : B.θ ≤ η) (p : 0 ≤ ε) : B.Follows η R ε y fun _ => y :=
  ⟨tight_const c s r l, .const fun τ => (c τ).2, fun _ => s, (OnParts.const Z B.ξ le_rfl).mono p fun U u => by simp [cylinderFlag, (B.fibred u).cellFlag_const]⟩

theorem Tight.follows (t : B.Tight η R V) (m : -η ≤ V.mean) (c : CellIn S.InGaussianSubspaces F) (s : ∀ z, (F z).mean = 0 ∧ Upto R (F z))
    (e : ∀ τ, B.w * exc (V τ) (cellwise (S.c.kernel B.w) (bar Z B.h B.ξ (B.ξ + 1)) (F · (τ - η))) ≤ η * B.h) : B.Follows η R (130 * R * η) V F := by
  have p := (t.good 0).pos
  refine ⟨t, c, fun z => (s z).2, ((((OnParts.integral (levels R) fun τ => (t.good τ).onParts_excess_jet_le (c.stepwise.comp (· (τ - η))) (fun z => c.isIn z _) (e τ)).mul 2).add
    t.mean).add (.const Z B.ξ (show 0 ≤ 3 * η by positivity))).mono (by rw [levels_univ t.pos.le]; nlinarith [t.one_le]) fun U u => ?_⟩
  have f := B.fibred u
  grw [dist_le_integral_excess (B.rk_top u) (t.upto_on U) (f.cellFlag_lawSupportedIn c fun z => (s z).2) p.le, f.mean_cellFlag c]
  simp only [s, meanOver_const (B.mass_pos u), f.cellFlag_apply c, Flag.map_apply]
  linarith [neg_abs_le ((B.on U V).mean - V.mean)]

namespace Follows
variable (f : B.Follows η R ε V F)
include f

theorem mono (l : η ≤ η') (k : R ≤ R') (e : ε ≤ ε') : B.Follows η' R' ε' V F :=
  ⟨f.toTight.mono l k, f.cells, fun z => upto_mono (f.valuesBounded z) k, f.near.mono e fun _ _ => le_rfl⟩

variable [S.Spreading] (f' : B.Follows η R ε V' F')
include f'

theorem integral_le : ∫ z in unitBand Z B.ξ, |pair (F z) (F' z) - pair V V'| ≤ 336 * R ^ 2 * η + 2 * R * ε := by
  refine OnParts.integral_le B.wide.pos (f.cells.stepwise.map₂ f'.cells.stepwise pair)
    (((f.pair f'.toTight).add ((f.near.add f'.near).mul R f.pos.le)).mono (by linarith) fun U u => ?_)
  have a := Probes.abs_pair_sub (f.upto_on U) (B.on U V') (B.cylinderFlag U F')
  have b := Probes.abs_pair_sub ((B.fibred u).cellFlag_lawSupportedIn f'.cells f'.valuesBounded) (B.on U V) (B.cylinderFlag U F)
  rw [Flag.pair_comm, Flag.pair_comm _ (B.cylinderFlag U F)] at b
  grw [← (B.fibred u).pair_cellFlag f.cells f'.cells, mul_add, ← a, ← b]; simp only [cylinderFlag]; grind

end Follows

theorem exists_sum [S.Spreading] (V V' : L.SubspaceFlag) (r : 1 ≤ R) (m : 1 ≤ M) : ∃ W, ∀ {B : Band S} {η ε F F'}, B.Follows η R ε V F → B.Follows η R ε V' F' →
    B.Follows (9 * R * M * η) (3 * R) (2 * ε + M⁻¹ + 4000 * R ^ 2 * M * η) W fun z => F z + F' z := by
  obtain ⟨φ, s, A, card, k⟩ := exists_grid (L.Sub Unit) (show 0 < M⁻¹ by positivity) (zero_le_one.trans r)
  refine ⟨V.comp φ s + V', fun {B η ε F F'} f f' => ?_⟩
  have p := (f.good 0).pos
  obtain ⟨fin, up, k'⟩ := k V
  obtain ⟨below, above⟩ := k' f.upto
  have δ : M⁻¹ ≤ R := (inv_le_one_of_one_le₀ m).trans r
  have rm := one_le_mul_of_one_le_of_one_le r m
  have le : η ≤ 9 * R * M * η := le_mul_of_one_le_left p.le (by linarith)
  have g τ : B.Good η (V.comp φ s τ) := by
    rw [comp_eq_on, Flag.on]; split_ifs
    exacts [good_const (isLat_constW S).bot (f.good 0).le, f.good _, good_const (isLat_constW S).top (f.good 0).le]
  generalize V.comp φ s = W at *
  have t : B.Tight (9 * R * M * η) (3 * R) W := ⟨by linarith, upto_mono up (by linarith), fun τ => (g τ).mono le⟩
  have t' := f'.toTight.mono le (show R ≤ 3 * R by linarith)
  have T : B.Tight (9 * R * M * η) (3 * R) (W + V') := by
    refine ⟨t.one_le, upto_mono (upto_add up f'.upto) (by linarith), fun c => Good.mono (η := (2 * A.card + 1) * η) ?_
      (by rw [div_inv_eq_mul] at card; gcongr ?_ * _; linarith)⟩
    rw [add_apply_finite fin]; clear fin card k
    induction A using Finset.cons_induction with
    | empty => simpa using good_const (isLat_constW S).bot (f.good 0).le
    | cons a A n ih => rw [Finset.sup_cons, Finset.card_cons]; exact (((g a).inf (f'.good _)).sup ih).mono (by push_cast; linarith)
  have i z : (F z + F' z).In S.InGaussianSubspaces := (f.cells.isIn z).add (f'.cells.isIn z) (isLat_inW S) (On.closed _ _)
  refine ⟨T, ⟨f.cells.stepwise.map₂ f'.cells.stepwise (· + ·), i⟩, fun z => upto_mono (upto_add (f.valuesBounded z) (f'.valuesBounded z)) (by linarith),
    (((f.near.add f'.near).add (.const Z B.ξ (show 0 ≤ M⁻¹ by positivity))).add ((T.mean.add t.mean).add t'.mean)).mono
      (by linarith [show 0 ≤ R ^ 2 * M * η by positivity]) fun U u => ?_⟩
  have a : dist (B.on U (W + V')) (B.on U W + B.on U V') = _ := Flag.dist_of_le (map_add_le fun _ _ => jet_sup ..)
  have b : dist (B.on U W) (B.on U V) ≤ M⁻¹ := by
    have := mean_mono (map_mono (jet (B.K U)) above)
    rw [map_shift, mean_shift, B.rk_top u] at this
    rw [Flag.dist_of_le (map_mono _ below)]; linarith
  have c := Flag.dist_add_le (B.on U V') (B.cylinderFlag U F') (B.cylinderFlag U F)
  rw [add_comm, add_comm (B.cylinderFlag U F')] at c
  grw [cylinderFlag, (B.fibred u).cellFlag_add f.cells f'.cells i, dist_triangle4 _ (B.on U W + B.on U V') (B.cylinderFlag U F + B.on U V'), a, Flag.dist_add_le, c,
    dist_triangle (B.on U W) (B.on U V), b, mean_add, mean_add]
  linarith [neg_abs_le ((B.on U (W + V')).mean - (W.mean + V'.mean)), le_abs_self ((B.on U W).mean - W.mean), le_abs_self ((B.on U V').mean - V'.mean)]

end Band
end FiniteCoverTheory.Converse.Thick
