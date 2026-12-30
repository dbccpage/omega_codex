import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.ProductNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.CuttingAndGluing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Near.Copy (whole)
open Fibres (derive polars)
open Layers (DegreeFunctionEnd limit)
open Real (exp exp_pos)

variable {P : Type} [Divisors P] {d l : ℕ} [NeZero d] {b : Band P} {β : ℂ} {w : ℝ} {C C' : P → ℝ} {Ω Ω' : Set P} (k : List (LinePolynomialData d b))

def top : P → ℝ := k.foldr (·.υ ⊔ ·) 0

theorem convex_top : IsConvex (top k) := k.rec .zero fun x _ => (IsConvex.of_unit x.unit).max

theorem top_le {p} {c : ℝ} : top k p ≤ c ↔ 0 ≤ c ∧ ∀ x ∈ k, x.υ p ≤ c := by
  induction k with
  | nil => simp [top]
  | cons x k ih => exact sup_le_iff.trans ((and_congr_right' ih).trans (by simp [and_left_comm]))

theorem le_top (p) : 0 ≤ top k p ∧ ∀ x ∈ k, x.υ p ≤ top k p := (top_le k).1 le_rfl

theorem exists_top {p} (q : 0 < top k p) : ∃ x : {x | x ∈ k}, top k p ≤ x.1.υ p := by
  induction k with
  | nil => exact absurd q (lt_irrefl 0)
  | cons x k ih =>
  obtain l | l := le_total (top k p) (x.υ p)
  · exact ⟨⟨x, .head _⟩, max_le le_rfl l⟩
  obtain ⟨y, le⟩ := ih (q.trans_le (max_le l le_rfl))
  exact ⟨⟨y, .tail _ y.2⟩, max_le (l.trans le) le⟩

def inner (C : P → ℝ) : P → ℝ := C ⊓ ((3 : ℝ) • b.a - top k)

def LinePolynomialData.outer (x : LinePolynomialData d b) (C : P → ℝ) : P → ℝ := C ⊓ (x.υ - b.z) ⊓ (b.V - b.z - x.υ)

abbrev global (H : (convex P).Convex) : Test H := product d H k (·.θ)

abbrev single (H : (convex P).Convex) (β : ℂ) : Test H := product d H k fun x => x.θ + x.ξ β

theorem concave_inf (x : IsConvex (-C)) (y : IsConvex (-C')) : IsConvex (-(C ⊓ C')) := neg_inf C C' ▸ x.max y

namespace Band

variable (b) in
theorem convex_z : IsConvex b.z := b.eq ▸ (IsConvex.of_unit b.unit).max .zero

variable (b) in
theorem z_eq (p) : b.z p = max (b.a p) 0 := congrFun b.eq.symm p

theorem Holds.mono (h : b.Holds Ω C) (s : Ω ⊆ Ω') : b.Holds Ω' C := ⟨h.1, fun _ p => (h.2 p).imp_right (s ·)⟩

theorem Holds.inner (h : b.Holds Ω C) : b.Holds {p ∈ Ω | ∀ x ∈ k, x.υ p < 3 * b.z p} (inner k C) :=
  ⟨concave_inf h.1 (((convex_top k).add (.of_unit (neg_mem (Submodule.smul_mem _ (3 : ℝ) b.unit)))).congr fun _ => by simp [sub_eq_add_neg]), fun p q =>
    have q := lt_min_iff.1 q
    ⟨(min_le_left ..).trans (h.2 q.1).1, (h.2 q.1).2, fun x m => by
      have : 0 < 3 * b.a p - top k p := q.2
      linarith [(le_top k p).2 x m, b.z_eq p, le_max_left (b.a p) 0]⟩⟩

def error (b : Band P) (n : ℕ) (w : ℝ) (l : ℕ) : ℝ := (n + b.B) * (2 * b.B) ^ n * (w + exp (-l / 4))

theorem Good.error_nonneg (g : b.Good β w l) (n) : 0 ≤ b.error n w l := by have := b.one_le; have := g.nonneg; unfold error; positivity

end Band

theorem LinePolynomialData.convex (x : LinePolynomialData d b) : IsConvex (x.υ ⊔ 0) := (IsConvex.of_unit x.unit).max .zero

section
variable (good : b.Good β w l) (holds : b.Holds (b.sector β w l) C)
include good holds

theorem LinePolynomialData.inner {k : List (LinePolynomialData d b)} {x : LinePolynomialData d b} (m : x ∈ k) :
    HasLimitingNorm d b.U (x.υ ⊔ 0) {inner k C} (x.θ + x.ξ β) b.B 0 ∧ ∀ ε > 0, ∃ π, HasLimitingNorm d b.U 0 {inner k C} (fun j => (x.θ + x.ξ β) j - π) 0 ε :=
  x.line good ((holds.inner k).mono fun _ h => ⟨h.1, h.2 x m⟩)

theorem eventually_single : ∀ᶠ H in polars P, Always d H b.U {inner k C} fun h χ m =>
    ∀ K ≥ (1 : ℝ), (∀ x ∈ k, IsConvex (h - K • (x.υ ⊔ 0))) → K ^ k.length * |single k H β χ| ≤ b.B ^ k.length * m :=
  eventually_norm (Z := fun x : LinePolynomialData d b => x.υ ⊔ 0) b.convex.1 (zero_le_one.trans b.one_le) fun x m => ⟨x.convex, (x.inner good holds m).1⟩

theorem exists_single (low : IsConvex (b.U - b.Z)) {ε : ℝ} (ε0 : 0 < ε) : ∃ π, ∀ᶠ H in polars P,
    Always d H b.U {inner k C} fun _ χ m => |single k H β χ - derive H (Cox.const d 0) π χ 0| ≤ ε * m :=
  exists_finite (Z := fun x : LinePolynomialData d b => x.υ ⊔ 0) b.convex.1 (zero_le_one.trans b.one_le) (fun x m => ⟨x.convex, (x.inner good holds m).1⟩)
    (fun x _ => (low.add x.long).congr fun _ => by simp) (fun x m => (x.inner good holds m).2) ε0

theorem eventually_inner : ∀ᶠ H in polars P, Always d H b.U {inner k C} fun h χ m =>
    ∀ N ≥ (1 : ℝ), IsConvex (h - N • b.Z) → N ^ k.length * |single k H β χ - global k H χ| ≤ b.error k.length w l * m := by
  have B1 := b.one_le; have w0 := good.nonneg
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun x m => ((x.inner good holds m).1.mild b.convex.1 x.convex (by positivity) le_rfl).and
    ((x.small good ((holds.inner k).mono fun _ => And.left)).mild b.convex.1 b.convex.2 (by positivity) le_rfl))] with H all A _ F R _ _ _ h E am u thick on N one z
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  have := S.le (M := M) (.change (a := 2 * b.B) (b := w + exp (-l / 4)) (l := k) (f := fun x => N • limit H (Cox.const d 0) (x.θ + x.ξ β))
    (g := fun x => N • limit H (Cox.const d 0) x.θ) (Q := fun M => ∀ C' ∈ ({inner k C} : Set _), S.T.LiesOn C' M) fun x m => by
      have p := (all x m).1 S rfl u N one ((z.add (x.long.const_mul (zero_le_one.trans one))).congr fun _ => by dsimp; ring)
      have q := (all x m).2 S rfl u N one z
      refine ⟨p.mono (by linarith), ?_, ?_⟩
      · simpa [limit_add] using (p.sub q).mono (b := 2 * b.B) (by linarith [good.small])
      rw [limit_add, smul_add, add_sub_cancel_left]; exact q.mono (by nlinarith [exp_pos (-l / 4)])) fun C m => S.lies.2 (e ▸ on C m)
  rw [prod_smul, prod_smul, mass, chi] at this
  refine le_trans ?_ (this.trans (by have := size_nonneg h E; unfold Band.error; gcongr; linarith))
  simp [abs_of_pos (one_pos.trans_le one), product, ← mul_sub]

set_option maxHeartbeats 400000 in
theorem eventually_outer {x} (mem : x ∈ k) : ∀ᶠ H in polars P, Always d H b.U {x.outer C} fun h χ m =>
    ∀ N ≥ (1 : ℝ), IsConvex (h - N • b.Z) → N ^ k.length * |global k H χ| ≤ b.error k.length w l * m := by
  have B1 := b.one_le; have w0 := good.nonneg
  have flat := x.flat (l := l) (C := x.outer C) (by have := good.deep; omega)
    ⟨concave_inf (concave_inf holds.1 ((b.convex_z.add (.of_unit (neg_mem x.unit))).congr fun _ => by dsimp; ring))
      (((b.concave.add b.convex_z).add (.of_unit x.unit)).congr fun _ => by dsimp; ring), fun p q =>
      have q := lt_min_iff.1 q; have r := lt_min_iff.1 q.1
      ⟨(min_le_left ..).trans ((min_le_left ..).trans (holds.2 r.1).1), sub_pos.1 r.2, sub_pos.1 q.2, (holds.2 r.1).2.2⟩⟩
  filter_upwards [eventually_stage (d := d) ((k.finite_toSet.eventually_all.2 fun x _ => x.exact.mild b.convex.1 b.convex.2 (by positivity) le_rfl).and
    (flat.mild b.convex.1 b.convex.2 (by positivity) le_rfl))] with H all A _ F R _ _ _ h E am u thick on N one z
  obtain ⟨S, all, flat⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  have wall : Layers.Within (N • limit H (Cox.const d 0) x.θ) M _ := (flat S rfl u N one z).within fun C m => S.lies.2 (e ▸ on C m)
  have each (x : LinePolynomialData d b) (m : x ∈ k) : Layers.Mild S.T (N • limit H (Cox.const d 0) x.θ) b.B :=
    ((all x m S rfl u N one z).mono (b := b.B) (by simp)).everywhere (one_pos.trans_le B1) fun _ _ => False.elim
  replace wall := Layers.Mild.factor (f := fun x : LinePolynomialData d b => N • limit H (Cox.const d 0) x.θ) S.div B1 each mem wall
  have := wall one_pos (S.test fun _ => True)
  rw [prod_smul, S.chi, mass, chi, one_mul, mul_zero, add_zero, ← mul_assoc, ← mul_assoc, mul_comm _ b.B] at this
  refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_right (by clear * - B1 w0; have := k.length.cast_nonneg (α := ℝ); unfold Band.error; gcongr ?_ * ?_ ^ _ * ?_ <;> linarith) (size_nonneg h E)))
  simp [abs_of_pos (one_pos.trans_le one), product]

end

end FormsAsCovers.Summit.Far.Scales
