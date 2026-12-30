import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.ApproximateRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes

section
variable {P A R : Type} [Ring A] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole] {H : S.Convex} [Ring R] [BigLength R] {h h' g γ γ' : S.under H}
  {E : (F.axes H).Mod R}

variable (F H) in
abbrev equations : Set (F.Alg H) := {s | F.value s = 1}

theorem eq_of_equation {s} (u : s ∈ equations F H) (m : s ∈ F.deg H g) : s = F.of g 1 := (of_value m).symm.trans (congrArg _ u)

theorem thin_equations (p : 0 ≤ g.1) : thin (equations F H) h g E = loss h g (F.of g 1) E :=
  (thin_le_of (loss_nonneg ..) fun _ u m => (eq_of_equation u m ▸ le_rfl)).antisymm (loss_le_thin (value_of (F.one p)) (of_mem ..))

theorem form_x (p : 0 ≤ g.1) : ((F.cox H).form g).x = F.of g 1 := ite_eq_left p

theorem tendsto_thin_equations (am : IsAmple (F.rich H) h) (p : 0 ≤ γ.1) (q : 0 ≤ γ'.1) (l : ∃ c : ℝ, γ'.1 ≤ c • γ.1)
    (t : Tendsto (fun θ : ℝ => thin (equations F H) h (θ • γ) E) (𝓝[>] 0) (𝓝 0)) : Tendsto (fun θ : ℝ => thin (equations F H) h' (θ • γ') E) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, z, l⟩ : ∃ c > (0 : ℝ), γ'.1 ≤ c • γ.1 := let ⟨c, l⟩ := l; ⟨max c 1, by positivity, l.trans (smul_le_smul_of_nonneg_right (le_max_left ..) p)⟩
  obtain ⟨⟨K, u⟩, x, v, pos⟩ := And.intro (am.eventually h').exists ((am.eventually (c • γ - γ')).and (eventually_gt_atTop 0)).exists
  refine squeeze_zero' (.of_forall fun _ => thin_nonneg ..) ?_ (Transport.tendsto_stretch t (cost d K * (1 + cost d 1)) z)
  filter_upwards [Ioc_mem_nhdsGT (one_div_pos.2 pos)] with θ m
  grw [thin_le am.nef u, mul_assoc]
  refine mul_le_mul_of_nonneg_left (thin_mono am.nef (a := θ • (c • γ - γ')) (.of_le am.nef (mul_smul θ x h ▸ v.smul m.1.le) ((le_div_iff₀ pos).1 m.2)) (of_mem _ 1)
    (fun s (e : _ = _) => ?_) (by module) E) (cost_twist_constant_pos ..).le
  have := value_of (F := F) (g := θ • (c • γ - γ')) (F.one (smul_nonneg m.1.le (sub_nonneg.2 l)))
  change F.value _ = 1 ∧ F.value _ = 1
  rw [map_mul, map_mul, this, e, mul_one, and_self]

theorem thickOn_iff (p : 0 ≤ γ.1) : FormsAsCovers.Near.ThickOn (F.cox H) γ E ↔ Tendsto (fun θ : ℝ => thin (equations F H) (F.axes H).h (θ • γ) E) (𝓝[>] 0) (𝓝 0) :=
  tendsto_congr' <| eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => by
    have q : 0 ≤ (θ • γ).1 := smul_nonneg z.le p
    dsimp only; rw [thin_equations q, ← size_polar, FormsAsCovers.Summit.Transport.size_res, form_x q]; rfl

end

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' n n' N : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Lines ι X X'}
  {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {W : WideMod Y H R} {m η B : ℝ}

theorem mem_window {l : Stage d} (m : n ∈ Icc 1 N) : n • l.h ∈ l.window N := ⟨by simpa using nef_sub l.ample.nef (mem_Icc.1 m).1, nef_sub l.ample.nef (mem_Icc.1 m).2⟩

variable (f H H') in
structure Levels where
  fits : f.Fits H H'
  h : Deg H'
  kill : Set (Form (X'.self.all.deg H'))
  ample : IsAmple (X'.self.all.rich H') h
  nonneg : 0 ≤ h.1
  large (D : Deg H') : ∃ c : ℝ, D.1 ≤ c • h.1

variable (d d') in
structure Sizes (m : ℕ) where
  (N L : ℕ)
  M : ℕ+
  pos : 1 ≤ N ∧ 1 ≤ L
  long : 2 * (d' + 2) ^ 2 ≤ N
  many : m * (d' + 1) ≤ N
  le : 2 * N + L + reach d d' m ≤ M
  worth {l : Stage d'} {t : l.Cx → ℝ} {a : ℝ} : l.κ.unit = ∅ → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → l.κ.IsAdditive l.h t → 0 ≤ a →
    (∀ Q, l.κ.Has l.h Q → |t Q| ≤ a * size l.h Q) → ∃ σ, IsTestValue l N a t σ
  bare (l : Stage d') (W : l.Mod) : ∃ Q, IsBare l l.ample.axes (2 * N) L W Q

variable (d d') in
theorem exists_sizes [NeZero d'] (m N : ℕ) : ∃ z : Sizes d d' m, N ≤ z.N := by
  obtain ⟨K, worth, l⟩ := ((exists_isTestExtension d').and (eventually_gt_atTop (N + (2 * (d' + 2) ^ 2 + m * (d' + 1))))).exists
  obtain ⟨L, bare, p⟩ := ((exists_bare d' (2 * K)).and (eventually_ge_atTop 1)).exists
  exact ⟨⟨K, L, ⟨_, by omega⟩, ⟨by omega, p⟩, by omega, by omega, le_refl (2 * K + L + reach d d' m), worth, fun l => bare l l.ample.axes rfl⟩, le_self_add.trans l.le⟩

namespace Sizes
variable {k : ℕ} (z : Sizes d d' k)

def period (n : ℕ) : ℕ+ := 16 * z.M * 4 ^ n

theorem cast_period : ((z.period n : ℕ) : ℝ) = 16 * (z.M : ℕ) * 4 ^ n := by simp [period]

def error (_ : Sizes d d' k) (n : ℕ) (m η : ℝ) : ℝ := freeCostModuleDefectConstant d d' k * (m / 2 ^ n + η)

def gain : ℝ := (16 * (z.M : ℕ)) ^ k

end Sizes

namespace Levels
variable (L : Levels f H H') (S : Shift f Y) (z : Sizes d d' (Fintype.card ι))

def pol (n : ℕ) : Deg H' := L.h + (4 ^ n : ℝ) • L.fits.ends

theorem ample_pol (n) : IsAmple (X'.self.all.rich H') (L.pol n) := L.ample.add (PointedCone.smul_mem _ (by simp) L.fits.convex_ends)

theorem ends_nonneg : 0 ≤ L.fits.ends.1 := by rw [Lines.Fits.ends, Submodule.coe_sum]; exact sum_nonneg fun _ _ => le_sup_right

theorem le_pol (n) : L.h.1 ≤ (L.pol n).1 := le_add_of_nonneg_right (smul_nonneg (by simp) L.ends_nonneg)

theorem pol_nonneg (n) : 0 ≤ (L.pol n).1 := L.nonneg.trans (L.le_pol n)

theorem mid_pol (n) : L.fits.mid (L.pol n) = L.fits.mid L.h := by simp [pol]

theorem nef_mid : L.fits.mid L.h ∈ (X.self.all.rich H).nef := f.convex_zero L.ample.nef

variable (R) in
abbrev stage (n : ℕ) : Stage d' := ⟨⟨X'.self.all.rich H', ⟨R⟩⟩, Frame.moves X'.self H', L.pol n, L.ample_pol n, equations _ H', L.kill, ∅⟩

structure Has (Q : (X'.self.all.axes H').Mod R) : Prop where
  thick : FormsAsCovers.Near.ThickOn (X'.self.all.cox H') L.h Q
  kill : ∀ y ∈ L.kill, Shear.sec y.cen y.g Q = 0

structure Late (n : ℕ) : Prop where
  pos : n ≠ 0
  slope (e : ι × Bool) : f.slope L.h e ≤ 2 ^ n
  small : ∀ y ∈ L.kill, Dom (X'.self.all.rich H') (((z.N + z.L : ℕ) : ℝ)⁻¹ • L.h) y.g

variable (R) in
structure Bounds (t : (X'.self.all.axes H').Mod R → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  add ⦃E F G⦄ : IsExt E F G → L.Has E → L.Has F → L.Has G → t F = t E + t G
  le {K : ℝ} {E} : 1 ≤ K → L.Has E → K ^ Fintype.card ι * |t E| ≤ B * size (L.h + K • L.fits.ends) E

structure IsRegular (M : ℕ) (W : WideMod Y H R) (m η : ℝ) : Prop where
  exact : ∃ 𝔹 : Axes (Y.wide.deg H) d, 𝔹.h = L.fits.mid L.h ∧ ∀ a, Dom (Y.wide.rich H) ((M : ℝ) • L.fits.mid L.h) a → koszulHomologyLength₃ 𝔹 W a ≤ η
  len_le {a : Deg H} : Dom (Y.wide.rich H) ((M : ℝ) • L.fits.mid L.h) a → len (W.obj a) ≤ m
  thick {ε : ℝ} : 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a, Dom (Y.wide.rich H) ((M : ℝ) • L.fits.mid L.h) a →
    isoError (W.act a (a + θ • L.fits.mid L.h) (Y.wide.of (θ • L.fits.mid L.h) 1)) ≤ ε
  kill : ∀ y ∈ L.kill, ∀ a c, W.act a c ((S.toWide L.fits).alg y.x) = 0

def norm (_ : Levels f H H') (B : ℝ) (n : ℕ) : ℝ := B / (4 ^ n) ^ Fintype.card ι

structure IsRow (n N : ℕ) (c : Deg H') : Prop where
  breadth (i : ι) : 4 ^ n / 4 ≤ f.breadth i c ∧ f.breadth i c ≤ N * (3 * 4 ^ n)
  mid : Dom (X.self.all.rich H) ((N : ℝ) • L.fits.mid L.h) (L.fits.mid c)

variable {L S z} {Q : (X'.self.all.axes H').Mod R} {t : (X'.self.all.axes H').Mod R → ℝ} {T : ℕ+} {c : Deg H'}

theorem thick_iff : Tendsto (fun θ : ℝ => thin (equations _ H') (L.pol n) (θ • L.pol n) Q) (𝓝[>] 0) (𝓝 0) ↔ FormsAsCovers.Near.ThickOn (X'.self.all.cox H') L.h Q :=
  .trans ⟨tendsto_thin_equations (L.ample_pol n) (L.pol_nonneg n) L.nonneg ⟨1, by simpa using L.le_pol n⟩,
    tendsto_thin_equations .polar L.nonneg (L.pol_nonneg n) (L.large _)⟩ (thickOn_iff L.nonneg).symm

theorem has_iff : (L.stage R n).κ.Has (L.pol n) Q ↔ L.Has Q := ⟨fun h => ⟨thick_iff.1 h.1, h.2⟩, fun h => ⟨thick_iff.2 h.1, h.2, fun _ => False.elim⟩⟩

theorem Bounds.norm_nonneg (h : L.Bounds R t B) : 0 ≤ L.norm B n := div_nonneg h.1 (by simp)

theorem Bounds.abs_le (h : L.Bounds R t B) (q : L.Has Q) : |t Q| ≤ L.norm B n * size (L.pol n) Q := by
  rw [norm, div_mul_eq_mul_div, le_div_iff₀' (by simp)]; exact h.le (one_le_pow₀ (by simp)) q

theorem scale_le {x y : ℝ} (h : |x| ≤ L.norm B n * y) : |(z.period n : ℕ) ^ Fintype.card ι * x| ≤ z.gain * B * y := by
  grw [abs_mul, h, abs_of_nonneg (by positivity), z.cast_period, norm, mul_pow _ (4 ^ n), Sizes.gain]; exact le_of_eq (by field_simp)

theorem IsRegular.nonneg {M} (w : L.IsRegular S M W m η) : 0 ≤ m ∧ 0 ≤ η :=
  have d := Dom.zero (PointedCone.smul_mem _ M.cast_nonneg L.nef_mid)
  ⟨(len_nonneg _).trans (w.len_le d), w.exact.elim fun _ h => koszulHomologyLength_nonneg₂.trans (h.2 _ d)⟩

theorem dom_of_window (h : c ∈ (L.stage R n).window N) : Dom (X.self.all.rich H) ((N : ℝ) • L.fits.mid L.h) (L.fits.mid c) :=
  .of_nef (f.convex_zero (sub_add_cancel c (L.pol n) ▸ add_mem h.1 (L.ample_pol n).nef))
    (by rw [Nat.cast_smul_eq_nsmul, ← L.mid_pol n, ← map_nsmul, ← map_sub]; exact f.convex_zero h.2)

theorem _root_.FormsAsCovers.Summit.Far.Line.Shift.free_kill {k : f.Fits H H'} {y : Form (X'.self.all.deg H')} (h : ∀ a c, W.act a c ((S.toWide k).alg y.x) = 0) (a c) :
    (S.free k T W).act a c y.x = 0 := by
  obtain e | e := ne_or_eq (y.g + a) c
  · exact GrMod.act_of_ne _ y.mem e
  rw [← cancel_mono ((S.corner k T W).incl.app c), GrMod.Hom.comm, GrMod.restrict_act _ _ _ _ (eq_sub_of_add_eq e ▸ y.mem), h]
  simp

theorem IsRegular.covers {M : ℕ} {ε : ℝ} (w : L.IsRegular S M W m η) (T n) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃c c'⦄, c + θ • L.pol n = c' → f.Within T c →
    f.Within T c' → Dom (Y.wide.rich H) ((M : ℝ) • L.fits.mid L.h) (L.fits.mid c) →
      len ((S.free L.fits T W).obj c') ≤ rank ((S.free L.fits T W).act c c' (X'.self.all.of (θ • L.pol n) 1)) + ε := by
  have lim : Tendsto (fun θ : ℝ => (∑ i, |θ * f.breadth i (L.pol n)|) / (T : ℕ) * m) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [w.thick (div_pos p three_pos), lim.eventually_le_const (div_pos p three_pos), self_mem_nhdsWithin] with θ x y (pos : 0 < θ)
  rintro c _ rfl u v dom
  have := S.isoError_free (W := W) L.fits (g := θ • L.pol n) (smul_nonneg pos.le (L.pol_nonneg n)) u v
  grw [isoError_eq_sub, map_smul L.fits.mid, mid_pol, x _ dom, w.len_le dom] at this
  simp only [map_smul, smul_eq_mul] at this
  generalize (S.free L.fits T W).act c (c + θ • L.pol n) (X'.self.all.of (θ • L.pol n) 1) = φ at this
  linarith [rank_le_src φ]

namespace Late
variable (l : L.Late z n)
include l

theorem mono (le : n ≤ n') : L.Late z n' := ⟨by have := l.pos; omega, fun e => (l.slope e).trans (pow_le_pow_right₀ one_le_two le), l.small⟩

theorem isSmall (one : 1 ≤ N) (le : N ≤ z.N + z.L) : (L.stage R n).κ.Small (X'.self.all.rich H') ((N : ℝ)⁻¹ • L.pol n) :=
  small_of_le (l := L.stage R n) ⟨fun y m => (l.small y m).mono (by
    rw [← smul_sub]; exact PointedCone.smul_mem _ (by positivity) (Set.mem_of_eq_of_mem (add_sub_cancel_left ..) (PointedCone.smul_mem _ (by simp) L.fits.convex_ends))),
      fun _ => False.elim⟩ one le

theorem exists_isTestExtension_of_bounds (h : L.Bounds R t B) : ∃ σ, IsTestValue (L.stage R n) z.N (L.norm B n) t σ := z.worth rfl (l.isSmall z.pos.1 le_self_add)
  (fun _ _ _ e x y w => h.add e (has_iff.1 x) (has_iff.1 y) (has_iff.1 w)) h.norm_nonneg fun _ q => h.abs_le (has_iff.1 q)

theorem two_le : (2 : ℝ) ≤ 2 ^ n ∧ (2 * 2 ^ n : ℝ) ≤ 4 ^ n :=
  have p := le_self_pow₀ (one_le_two (α := ℝ)) l.pos
  ⟨p, (mul_le_mul_of_nonneg_right p (by simp)).trans_eq (by rw [← mul_pow]; norm_num)⟩

theorem breadth (i) : 2 * 4 ^ n ≤ f.breadth i (L.pol n) ∧ f.breadth i (L.pol n) ≤ 3 * 4 ^ n := by
  rw [pol, map_add, map_smul, L.fits.breadth_ends, smul_eq_mul, f.breadth_eq]
  constructor <;> linarith [f.width (D := L.h.1) i L.ample.nef, l.slope (i, true), l.slope (i, false), l.two_le]

theorem up_le : (L.fits.up (L.fits.mid L.h)).1 ≤ ↑(L.h + (2 ^ n : ℝ) • L.fits.ends) := (f.prod_le L.ample.nef).trans <| add_le_add_right (by
  rw [Lines.Fits.ends, smul_sum, Submodule.coe_sum]; exact sum_le_sum fun e _ => smul_le_smul_of_nonneg_right (l.slope _) le_sup_right) _

theorem isRow_add {j N' : ℕ} (h : L.IsRow n N c) (le : N + j ≤ N') : L.IsRow n N' (c + j • L.pol n) := by
  replace le : (N + j : ℝ) ≤ N' := mod_cast le
  refine ⟨fun i => ?_, .of_le L.nef_mid ((h.mid.add ((Dom.refl L.nef_mid).smul j.cast_nonneg)).congr (by module) ?_) le⟩
  · rw [map_add, map_nsmul, nsmul_eq_mul]; constructor <;> nlinarith [h.breadth i, l.breadth i, j.cast_nonneg (α := ℝ), pow_pos (four_pos (α := ℝ)) n]
  rw [map_add, map_nsmul, mid_pol]; module

theorem isRow (h : c ∈ (L.stage R n).window N) : L.IsRow n N c := ⟨fun i => by
  have u : 0 ≤ f.breadth i (c - L.pol n) := f.width i h.1
  have v : 0 ≤ f.breadth i (N • L.pol n - c) := f.width i h.2
  simp only [map_sub, map_nsmul, nsmul_eq_mul] at u v
  constructor <;> nlinarith [l.breadth i, N.cast_nonneg (α := ℝ), pow_pos (four_pos (α := ℝ)) n], dom_of_window h⟩

theorem within (h : L.IsRow n N c) (le : N ≤ z.M) (k : z.period n ≤ T) : f.Within T c := fun i => ⟨le_trans (by positivity) (h.breadth i).1, by
  grw [← PNat.coe_le_coe .. |>.2 k, z.cast_period, (h.breadth i).2, le]; nlinarith [(z.M : ℕ).cast_nonneg (α := ℝ), pow_pos (four_pos (α := ℝ)) n]⟩

variable (w : L.IsRegular S z.M W m η)
include w

theorem koszulDefect_free_le_error (row : L.IsRow n (2 * z.N + z.L) c) : koszulHomologyLength₃ (L.ample_pol n).axes (S.free L.fits (z.period n) W) c ≤ z.error n m η := by
  obtain ⟨𝔹, e, ex⟩ := w.exact
  have two := l.two_le
  obtain ⟨K, lo, hi⟩ : ∃ K : ℕ, K ≤ (4 ^ n - 2 ^ n : ℝ) / 8 ∧ (4 ^ n - 2 ^ n : ℝ) / 8 < K + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have top : ((2 * z.N + z.L : ℕ) + reach d d' (Fintype.card ι) : ℝ) ≤ (z.M : ℕ) := mod_cast z.le
  have one : (1 : ℝ) ≤ (z.M : ℕ) := mod_cast z.M.pos
  refine (S.defect_free_le (K := K) L.fits _ W (L.ample_pol n).axes (L.ample_pol n) 𝔹 (e.trans (L.mid_pol n).symm) (δ := 16 * (z.M : ℕ) * 2 ^ n) (m := m) (η := η) ?_ (by positivity)
    (fun i => ⟨le_trans (by linarith) (l.breadth i).1, ?_⟩) (fun i => ⟨by linarith [row.breadth i], ?_⟩) fun j small a eq => ?_).trans_eq ?_
  · refine (add_nonneg (sub_nonneg.2 l.up_le) (smul_nonneg (show (0 : ℝ) ≤ 4 ^ n - 2 ^ n - 8 * K by linarith) L.ends_nonneg)).trans_eq ?_
    rw [IsAmple.axes_h, pol, e]; push_cast; module
  · rw [IsAmple.axes_h, pol, map_add, map_smul, L.fits.breadth_ends, smul_eq_mul, f.breadth_eq]; nlinarith only [l.slope (i, true), l.slope (i, false), two, hi, one]
  · grw [z.cast_period, (row.breadth i).2, IsAmple.axes_h, (l.breadth i).2, ← add_mul, top]; nlinarith only [one, two]
  · have u : Dom (X.self.all.rich H) (((z.M : ℕ) : ℝ) • L.fits.mid L.h) a := .of_le L.nef_mid
      ((row.mid.add (.of_abs L.nef_mid (x := j) (y := reach d d' (Fintype.card ι)) (mod_cast small))).congr (by module) (by rw [eq, e]; module)) top
    exact ⟨ex a u, w.len_le u⟩
  rw [z.cast_period, Sizes.error, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; field_simp

theorem isFair_free_of_flaw_le (k : z.period n ≤ T) {δ} (h : ∀ c, L.IsRow n (2 * z.N + z.L) c → koszulHomologyLength₃ (L.ample_pol n).axes (S.free L.fits T W) c ≤ δ) :
    IsNearlyRegularModule (L.stage R n) (2 * z.N + z.L) (S.free L.fits T W) δ := by
  have sub := window_mono (l := L.stage R n) (le_self_add.trans z.le)
  refine ⟨fun y m _ _ => Shift.free_kill (w.kill y m) .., fun ε p => (w.covers T n p).mono fun θ h s e mem c u v => ?_,
    ⟨m, fun c u => (S.len_free_le L.fits c).trans (w.len_le (dom_of_window (sub u)))⟩, fun j m => h _ (l.isRow (mem_window (l := L.stage R n) m))⟩
  obtain rfl := eq_of_equation e mem
  exact h rfl (l.within (l.isRow (sub u)) le_rfl k) (l.within (l.isRow (sub v)) le_rfl k) (dom_of_window (sub u))

theorem freeModule_nearlyRegular : IsNearlyRegularModule (L.stage R n) (2 * z.N + z.L) (S.free L.fits (z.period n) W) (z.error n m η) := l.isFair_free_of_flaw_le w le_rfl fun _ => l.koszulDefect_free_le_error w

end Late
end Levels
end FormsAsCovers.Summit.Far.Line
