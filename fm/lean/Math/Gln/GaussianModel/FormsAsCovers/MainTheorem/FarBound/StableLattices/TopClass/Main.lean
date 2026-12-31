import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.TopPairing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.GoodPrimeNode
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.Main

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
open Wild.Base (surface Fn ConstantUltraPower)
open NumberField (RingOfIntegers)
open scoped Grand.GradedComplexes NNReal

variable {P P' ι K Φ E V : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' N n w : ℕ} [NeZero d'] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Line.Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {Λ D : Degrees K Φ} [AddCommGroup E] [Module ℚ E] [Countable E] {b : Band P'} {k : List (LinePolynomialData d' b)} {t : ℚ} {a R B C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

variable {P₀ : Type} [Graph.Meets 1 P₀] {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {τ : Torus E X₀} {p : Bool → Far.Scales.Point b} {o j m M dim : ℕ} [Grand.HasField o]
  [IsPrincipalIdealRing (RingOfIntegers (Grand.Fld o))] [NeZero o] [NeZero N] [Graph.IsGauss (Grand.Fld o)] {G : Tests.Hecke.Good o N} {pr : P' → Graph.Pair o} {guides : Finset (Option ℝ)}

theorem eventually_window (N : ℕ) {c : ℝ} (C0 : 0 ≤ C) (pos : 0 < c) : ∀ᶠ n in atTop, ∀ᶠ w : ℕ in atTop, Cone.steps n ^ 26 * (4 * N * ⌈C * w / 16 ^ n⌉₊ + 2) ≤ c * w := by
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop (4 * N * C)).eventually_le_const (half_pos pos)] with n small
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos pos)).eventually_ge_atTop (8 ^ n * (4 * N + 2))] with w large
  have : (Cone.steps n : ℝ) ^ 26 ≤ 8 ^ n := by
    rw [Cone.steps, show (8 : ℝ) = 2 ^ 3 by norm_num]; push_cast; simp only [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
  grw [this, (Nat.ceil_lt_add_one (by positivity)).le]
  refine le_of_eq_of_le (b := 4 * N * C / 2 ^ n * w + 8 ^ n * (4 * N + 2)) ?_ (by grw [small, large]; exact le_of_eq (by ring))
  rw [show (16 : ℝ) = 8 * 2 by norm_num, mul_pow]; field_simp; ring

namespace Leads

theorem le_core {Ω : Submodule ℚ E} {ord} {r : PrimeToPointPath Y Ω ord τ.ord p} {ν : r.Node G pr guides} {T : Strip Ω} {A : Foot T τ} (h : Leads ν A) {q} (pos : 0 < b.V q) :
    ord T.y q - 2 * (j + T.K) * b.z q ≤ T.core ord j q := Strip.le_core.2
  ⟨by rw [← h.cuts.fast]; linarith only [mul_nonneg T.K.cast_nonneg (h.cuts.nonneg q)], fun i => by linarith only [h.covers q pos i, mul_nonneg j.cast_nonneg (h.cuts.nonneg q)]⟩

variable {Λ₀ : Degrees (ConstantUltraPower Y) (Fn Y)} {deg : V → Deg H} {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {σ : Scalars f E F.act} {T : Strip σ.Ω} {r : PrimeToPointPath Y σ.Ω σ.ord τ.ord p}
  {ν : r.Node G pr guides} {A : Foot T τ} (h : Leads ν A) (D₀ : (surface Y ⊤).Excess)
include h

theorem follows (same : ∀ φ, (σ.χ φ).1 = τ.fn Y φ) (allows : A.Allows Y j m M dim) (depth : j = n) : Follows b (Foot.stage allows D₀) T σ.ord (σ.χ · |>.1) n := by
  subst depth
  simp only [same]
  choose q eq using h.onto
  refine ⟨fun i φ l => Wild.Base.sec_mono (le_trans (fun x => ?_) (nsmul_le_nsmul_right allows.bounds.2 i)) (τ.isMonomial Y φ).mem,
    fun i φ l => Foot.mem_contracted allows D₀ fun x => ?_, Foot.dead allows D₀⟩
  · simpa [h.cuts.fast, posPart_def, negPart_def, eq] using l (q x)
  simpa [Strip.core, negPart_def, eq] using l (q x)

set_option maxHeartbeats 1000000 in
theorem stages (sec : σ.HasOrders (S := surface Y ⊤) τ.ord) {j m M : ℕ → ℕ} (allows : ∀ n, A.Allows Y (j n) (m n) (M n) dim) (slow : ∃ e, ∀ᶠ n in atTop, M n ≤ n ^ e) :
    ν.Stages fun n => Foot.stage (allows n) D₀ := by
  have regular (n i) := neg_le_iff_add_nonneg'.1 ((h.regular i).trans ((A.le_poles Y (allows n).le).trans (A.le_chart Y (allows n).le)))
  refine ⟨fun n i => ⟨1, one_pos, nsmul_nonneg (regular n i) _⟩, fun n a i => (h.curve a i).elim fun _ e => e ▸ Foot.divides (allows n) _,
    fun n => ⟨1, one_pos, nsmul_nonneg ?_ _⟩, fun n => h.holds n (allows n).le (allows n).pos, slow, ?_⟩
  · rw [h.fibre, Submodule.coe_neg, neg_neg]; exact neg_le_iff_add_nonneg'.1 (le_sup_left.trans (allows n).bounds.2)
  rintro n a _ _ pos _ ⟨i, mem, rfl⟩
  obtain ⟨c, le⟩ := A.exists_nil Y (allows n).le (h.nil i mem) (regular n i)
  refine nil_of_le (X := A.cross Y (allows n).le) (c := c * a) (Side.scalar sec (Side.root ⟨1, by rw [one_smul]; exact neg_le_iff_add_nonneg'.2 (regular n i)⟩ (inv_nonneg.2 a.cast_nonneg))) (le.trans ?_)
  rw [mul_smul, smul_add a, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ a, smul_inv_smul₀ (mod_cast pos.ne')]
  exact nsmul_le_nsmul_right (add_le_add le_rfl (le_self_nsmul (A.cross Y _).nonneg pos.ne')) _

end Leads
end FormsAsCovers.Summit.Far.Steady
