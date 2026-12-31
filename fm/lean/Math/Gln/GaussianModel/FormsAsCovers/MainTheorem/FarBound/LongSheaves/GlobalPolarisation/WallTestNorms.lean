import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.PolarisationExcess
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Slopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.FreeModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open RamanujanBound Filter Transport Scales
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)

variable {P₀ P ι : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d₀ d w : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  (f : Line.Product ι X₀ X) {b : Band P} (k : List (LinePolynomialData d b)) {u : P → ℝ} {a c R : ℝ}

structure IsLatticeEnlargement (σ : ℚ → P → P) (e : ℕ) (U : (convex P).Convex) (S Z : P → ℝ) (x : LinePolynomialData d b) (θ : ℕ → ℕ → Tests.Poly P) : Prop where
  pure ⦃w : ℕ⦄ : 0 < w → Long.IsPure e w U ((S + (w : ℝ) • Z) ∘ σ (w : ℚ)⁻¹) x (θ w)
  valid (w j) : θ w j ∈ MvPolynomial.supported ℝ (whole P).Div
  near : ∃ A ≥ 0, ∀ ⦃w : ℕ⦄, 0 < w → ∀ r > (0 : ℝ), Broad d (S + r⁻¹ • b.z) ∅ (x.θ - fun j => (w : ℝ)⁻¹ • (θ w j).rename (· ∘ σ w)) (A * r)
  finite ⦃w : ℕ⦄ : 0 < w → ∃ g, x.IsFat w g ∧ (∀ ε > 0, Faint d b (g - x.θ) ε (b.V - x.υ ⊔ 0)) ∧ ∀ C, Faint d b (g - θ w) 0 C

structure Walls where
  e : ℕ
  U : (convex P).Convex
  (S Z : P → ℝ)
  θ : LinePolynomialData d b → ℕ → ℕ → Tests.Poly P
  pos : 0 < e
  nef : IsConvex S ∧ IsConvex Z
  nonneg : 0 ≤ S ∧ 0 ≤ Z
  low : ∃ C, ∀ p, 0 < b.V p → |Z (f.pair (f.fst p) 0)| ≤ C * b.z p
  each : ∀ x ∈ k, IsLatticeEnlargement f.stretch e U S Z x (θ x)
  old (r p) : b.V (f.stretch r p) = b.V p ∧ b.z (f.stretch r p) = b.z p
  card : k.length = Fintype.card ι
  lines : ∃ r > (0 : ℝ), (∀ x ∈ k, ∃ i, r • f.υ i = x.υ) ∧ ∀ i, ∃ x ∈ k, r • f.υ i = x.υ

def tips (p : P) : ℝ := ∑ i, |f.υ i p|

abbrev middle (p : P) : P := f.pair (f.fst p) 0

theorem tips_eq : tips f = ∑ e, Line.pole f.υ e := funext fun p => by
  rw [Finset.sum_apply, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => ((Fintype.sum_bool _).trans (posPart_add_negPart _)).symm

theorem tips_nonneg (p) : 0 ≤ tips f p := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem convex_tips : IsConvex (tips f) := tips_eq f ▸ (convex P).Convex.sum_mem fun _ _ => f.lines.convex_pole _

theorem convex_middle (c : IsConvex u) : IsConvex (u ∘ middle f) := f.hom.isPull.convex (f.convex c)

theorem tips_stretch (r p) : tips f (f.stretch r p) = |(r : ℝ)| * tips f p := by simp [tips, Finset.mul_sum]

theorem eventually_near (c : IsConvex u) : ∀ᶠ M in atTop, ∀ p, |u p - u (middle f p)| ≤ M * tips f p := by
  filter_upwards [eventually_all.2 fun e => eventually_ge_atTop (f.lines.slope u e)] with M le p
  have sum (g : ι × Bool → _) : ∑ e, f.lines.slope u (g e) • Line.pole f.υ e ≤ M • tips f := by
    rw [tips_eq, Finset.smul_sum]; exact Finset.sum_le_sum fun e _ => smul_le_smul_of_nonneg_right (le (g e)) le_sup_right
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((f.lines.le_prod c).trans (add_le_add le_rfl (sum id)) p), sub_le_iff_le_add'.2 ((f.lines.prod_le c).trans (add_le_add le_rfl (sum _)) p)⟩

theorem always_scale {H s} {t : (Deg H → ℝ) → ℝ} (k : Always d H u s fun _ χ m => t χ ≤ a * m) (a0 : 0 ≤ a) (R0 : 0 < R) :
    Always d H 0 s fun h χ m => IsConvex (R • h - u) → t χ ≤ a * cost d R * m := fun _ _ F _ _ _ _ h E am _ thick on big =>
  (k (am.smul R0) big thick on).trans (by grw [size_le (A := F.rich H) am.nef (.of_abs am.nef (abs_of_pos R0).le), mul_assoc])

namespace Walls
variable {f k} (W : Walls f k)

def test (w : ℕ) (H : (convex P).Convex) : Test H := product d H k (W.θ · w)

def round (w : ℕ) : P → ℝ := (W.S + (w : ℝ) • W.Z) ∘ f.stretch (w : ℚ)⁻¹

theorem convex_round [f.IsPerfect] (pos : 0 < w) : IsConvex (W.round w) := (f.frobenius (by positivity)).hom.isPull.convex (W.nef.1.add (W.nef.2.const_mul w.cast_nonneg))

theorem round_middle (p) : W.round w (middle f p) = W.S (middle f p) + w * W.Z (middle f p) := by
  simp only [round, Function.comp, Line.Product.stretch, f.fst_pair, f.υ_pair, Pi.zero_apply, mul_zero]; rfl

theorem eventually_round : ∀ᶠ M in atTop, ∀ w > 0, ∀ p, |W.round w p - (W.S (middle f p) + w * W.Z (middle f p))| ≤ M * tips f p := by
  obtain ⟨M, M0, x, y⟩ := ((eventually_ge_atTop 0).and ((eventually_near f W.nef.1).and (eventually_near f W.nef.2))).exists
  filter_upwards [eventually_ge_atTop (M + M)] with M' le w pos p
  specialize x (f.stretch (w : ℚ)⁻¹ p); specialize y (f.stretch (w : ℚ)⁻¹ p)
  simp only [middle, f.fst_stretch, tips_stretch, Rat.cast_inv, Rat.cast_natCast, abs_inv, Nat.abs_cast] at x y
  have := tips_nonneg f p
  change |W.S _ + w * W.Z _ - _| ≤ _
  grw [add_sub_add_comm, ← mul_sub, abs_add_le, abs_mul, Nat.abs_cast, x.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left this w.cast_inv_le_one) M0), y, ← le]
  apply le_of_eq; field_simp

include W in
theorem exists_points : ∃ r ≥ (0 : ℝ), IsConvex (r • tips f - Long.points k) := by
  obtain ⟨r, r0, each, -⟩ := W.lines
  refine ⟨k.length * r, by positivity, ?_⟩
  clear W
  induction k with
  | nil => simpa [Long.points] using! IsConvex.zero
  | cons x k ih =>
  obtain ⟨⟨i, e⟩, rest⟩ := List.forall_mem_cons.1 each
  have : IsConvex (tips f - Line.pole f.υ (i, true)) := by
    rw [tips_eq, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]; exact (convex P).Convex.sum_mem fun _ _ => f.lines.convex_pole _
  refine ((ih rest).add (this.const_mul r0.le)).congr fun p => ?_
  change _ * tips f p - Long.points k p + r * (tips f p - max (f.υ i p) 0) = (k.length + 1 : ℕ) * r * tips f p - (max (x.υ p) 0 + Long.points k p)
  rw [← e, mul_sub, mul_max_of_nonneg _ _ r0.le, mul_zero]; push_cast; dsimp; ring

def Bounded (w : ℕ) (H : (convex P).Convex) (C G : P → ℝ) (R K B : ℝ) : Prop :=
  Always d H 0 {C} fun h χ m => IsConvex (R • h - (W.U.1 + G)) → IsConvex (R • h - K • tips f) → |W.test w H χ| ≤ B / K ^ Fintype.card ι * m

theorem eventually_low [f.IsPerfect] (R0 : 0 < R) : ∀ᶠ B in atTop, ∀ n : ℕ, ∀ᶠ j : ℕ in atTop, ∀ w > (0 : ℕ), ∀ ⦃C⦄, b.Under j (w / 2) C (Scales.lines k) →
    ∀ᶠ H in polars P, ∀ i ≤ n, W.Bounded w H C (W.round w) R (4 ^ i) B := by
  obtain ⟨r, r0, points⟩ := W.exists_points
  have := b.one_le; have e0 := W.pos
  filter_upwards [eventually_ge_atTop ((4 * b.B) ^ Fintype.card ι * cost d (R + r * R))] with B large n
  filter_upwards [eventually_ge_atTop 2, Long.eventually_beats (r := 4⁻¹) (by norm_num) 0 (4 ^ n)] with j two small w pos C under
  refine (Set.finite_Iic n).eventually_all.2 fun i (le : i ≤ n) => (Long.always_deep (K := 4 ^ i) (w := 1) (F := W.round w) (fun x m => (W.each x m).pure pos) (W.convex_round pos) (one_le_pow₀ (by simp)) two under
    ⟨one_pos, le_rfl⟩ ?_).mono fun H l _ _ _ _ _ _ _ h E am u thick on x y => (always_scale (R := R + r * R) l (by positivity) (by positivity) am u thick on
      (((x.add (y.const_mul r0)).add (points.const_mul (c := 4 ^ i) (by simp))).congr fun _ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)).trans (mul_le_mul_of_nonneg_right ?_ (size_nonneg ..))
  · grw [div_one, ← Real.exp_nat_mul, show W.e * (-j / (4 * W.e) : ℝ) = -4⁻¹ * j by field_simp, ← one_div (4 ^ i), le_div_iff₀' (by simp), pow_le_pow_right₀ (by simp) le]
    simpa using small
  grw [← large, W.card, ← mul_div_assoc, div_pow]; apply le_of_eq; ring

def fixed (M : ℝ) : P → ℝ := W.S ∘ middle f + M • tips f

def poles : P → ℝ := b.z + ((W.Z ∘ middle f)⁺ + (-b.V)⁺)

theorem convex_fixed {M} (M0 : 0 ≤ M) : IsConvex (W.fixed M) := (convex_middle f W.nef.1).add ((convex_tips f).const_mul M0)

theorem convex_poles : IsConvex W.poles := b.convex_z.add (((convex_middle f W.nef.2).max .zero).add (b.concave.max .zero))

theorem exists_poles : ∃ C, ∀ p, 0 < b.V p → W.poles p ≤ C * b.z p := W.low.elim fun C le => ⟨1 + C, fun p l => by
  change b.z p + (max (W.Z (middle f p)) 0 + max (-b.V p) 0) ≤ _
  grw [max_eq_right (neg_nonpos.2 l.le), max_le (le_abs_self _) (abs_nonneg (W.Z (middle f p))), le p l]; linarith⟩

theorem exists_top [f.IsPerfect] : ∃ M ≥ 0, ∀ R > 0, ∀ᶠ B in atTop, ∀ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ K ∈ Set.Icc 1 (exp (j / 16)), ∀ w > (0 : ℕ), ∀ ⦃C⦄, b.Under j (w / 2) C (Scales.lines k) →
    ∃ g ∈ Set.Icc 0 ((exp (-(16 * W.e : ℝ)⁻¹ * j) * w) • W.poles), IsConvex (c • W.fixed M + g) ∧ ∀ᶠ H in polars P, W.Bounded w H C (c • W.fixed M + g) R K B := by
  obtain ⟨⟨M, M0, near⟩, ⟨A, low⟩, ⟨s, s0, -, onto⟩, r, r0, points⟩ := And.intro ((eventually_ge_atTop 0).and W.eventually_round).exists (And.intro W.low (And.intro W.lines W.exists_points))
  obtain ⟨L, L1, first, second⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop A).and (eventually_ge_atTop (2 * M * Fintype.card ι / s)))).exists
  have := b.one_le; have z0 p : 0 ≤ b.z p := (le_sup_right.trans b.eq.le) p
  refine ⟨M, M0, fun R R0 => (eventually_ge_atTop (16 ^ Tests.Cox.const d 0 * (4 * b.B) ^ Fintype.card ι * cost d (2 * (R + r * R)))).mono fun B large c c0 => ?_⟩
  filter_upwards [Long.eventually_flat (U := W.U) (O := (W.Z ∘ middle f)⁺ + (-b.V)⁺) k W.pos (one_pos.trans_le L1) c0 (W.convex_fixed M0) (add_nonneg (posPart_nonneg _) (posPart_nonneg _))]
    with j flat K mem w pos C under
  have K1 := mem.1
  refine (flat K mem w (Nat.one_le_cast.2 pos) (F := W.round w) (fun x m => (W.each x m).pure pos) (W.convex_round pos) under (fun p => ?_) fun p l inside => ?_).imp fun g ⟨range, cv, k⟩ => ⟨range, cv,
    k.mono fun H l _ _ _ _ _ _ _ h E am u thick on x y => (always_scale (R := 2 * (R + r * R)) l (by positivity) (by positivity) am u thick on ?_).trans
      (mul_le_mul_of_nonneg_right (by grw [← large, W.card, div_pow]; apply le_of_eq; ring) (size_nonneg ..))⟩
  · change _ ≤ W.S (middle f p) + M * tips f p + L * w * (b.V p + b.z p + (max (W.Z (middle f p)) 0 + max (-b.V p) 0))
    grw [← show max (W.Z (middle f p)) 0 ≤ b.V p + b.z p + (max (W.Z (middle f p)) 0 + max (-b.V p) 0) by linarith [z0 p, le_max_left (-b.V p) 0], ← L1, ← le_max_left]
    linarith [le_of_abs_le (near w pos p)]
  · have : tips f p ≤ Fintype.card ι * (w * b.V p / s) := (Finset.sum_le_card_nsmul _ _ _ fun i _ => by
      obtain ⟨x, m, e⟩ := onto i
      exact (le_div_iff₀' s0).2 (by simpa [← e, abs_of_pos s0] using inside x m)).trans_eq (nsmul_eq_mul ..)
    have z := z0 p
    change W.S (middle f p) + M * tips f p ≤ _
    linear_combination neg_le_of_abs_le (near w pos p) + 2 * M * this + (w * 1 : ℝ) * neg_le_of_abs_le (low p l) + w * b.z p * first + w * b.V p * second
  exact ((((x.add (y.const_mul r0)).add (points.const_mul (zero_le_one.trans K1))).const_mul zero_le_two).add cv).congr fun _ => by dsimp; ring

end FormsAsCovers.Summit.Far.Global.Walls
