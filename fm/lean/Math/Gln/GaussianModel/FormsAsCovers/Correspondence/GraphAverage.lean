import Gln.GaussianModel.FormsAsCovers.Correspondence.CharacterMeans

noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter Topology MeasureTheory
open GaussianFoundations.Zeros (haar)
open GaussianFoundations.Ideles (Place pnorm DegOne)
open scoped BoundedContinuousFunction
variable {F : Type} [Field F] [NumberField F] {Z : Flow} {Fr : DegOne F → Z} {b : Place F → ℝ} {φ : Z → ℝ} {B : ℝ}

namespace Weights
variable (w : Weights)

theorem tendsto_position (j : Fin w.m) : Tendsto (fun L : ℝ => (j.1 + 1) * L) atTop atTop := tendsto_id.const_mul_atTop (by positivity)

theorem small {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ L (a : Fin w.m → ℝ), (∀ j, |a j| ≤ δ) → |∑ j, w.c L j * a j| < ε := by
  obtain ⟨C, le⟩ := w.bounded
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (w.m * C)
  refine ⟨δ, p, fun L a h => ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ (C * δ) fun j _ => ?_)).trans_lt (by simpa [mul_assoc] using l)⟩
  exact abs_mul (w.c L j) _ ▸ mul_le_mul (le L j) (h j) (abs_nonneg _) ((abs_nonneg _).trans (le L j))

theorem tendsto {f : ℝ → ℝ} {r} (t : Tendsto f atTop (𝓝 r)) : Tendsto (fun L => ∑ j, w.c L j * f ((j.1 + 1) * L)) atTop (𝓝 r) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, p, h⟩ := w.small e
  filter_upwards [eventually_all.2 fun j => Metric.tendsto_nhds.1 (t.comp (w.tendsto_position j)) δ p] with L l
  simpa [mul_sub, ← Finset.sum_mul, w.sum, Real.dist_eq] using h L _ fun j => (l j).le

end Weights

theorem Spreads.far {m} (h : Spreads Fr b m) (pos : ∀ v, Z.pos (Fr v) = Real.log (pnorm v.1)) (w : Weights) (c : Continuous φ) (k : HasCompactSupport φ) :
    Tendsto (fun L => mean Fr b (w.far L φ)) atTop (𝓝 (m * ∫ z, φ z)) := by
  simpa only [mean_far pos w c k] using w.tendsto (h c k)

variable (Fr b) in
def farMean (w : Weights) (ψ : Z → ℝ) (L : ℝ) : ℝ := ∑ j, w.c L j * mean Fr b (Z.shift (Z.real ((j.1 + 1) * L)) ψ)

variable (Fr b) in
def quiet (w : Weights) (𝒰 : Filter ℝ) (R : ℝ) : Set (Z →ᵇ ℝ) := {ψ | SupportedInSlab R ψ ∧ ∀ ε > 0, ∀ᶠ L in 𝒰, farMean Fr b w ψ L ≤ 1 / 3 + ε}

section
variable (pos : ∀ v, Z.pos (Fr v) = Real.log (pnorm v.1)) (le : ∀ v, |b v| ≤ B) (w : Weights) {𝒰 : Filter ℝ} (top : 𝒰 ≤ atTop)
include pos

theorem convex_graphAverage_set (R) : Convex ℝ (quiet Fr b w 𝒰 R) := fun ψ p χ q r s _ _ _ => ⟨fun z l => by simp [p.1 z l, q.1 z l], fun ε e => by
  filter_upwards [p.2 ε e, q.2 ε e] with L x y
  refine le_of_eq_of_le ?_ (Set.mem_Iic.1 (convex_Iic (1 / 3 + ε) (Set.mem_Iic.2 x) (Set.mem_Iic.2 y) ‹0 ≤ r› ‹0 ≤ s› ‹_›))
  simp only [farMean, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ⇑(r • ψ + s • χ) = r • ⇑ψ + s • ⇑χ from rfl, Flow.shift_add, Flow.shift_smul, Flow.shift_smul,
    mean_add pos (by fun_prop) (compact_smul (compact_shift p.1.compact _) r) (by fun_prop) (compact_smul (compact_shift q.1.compact _) s), mean_smul, mean_smul]
  ring⟩

include le top

theorem isClosed_graphAverage_set (R) : IsClosed (quiet Fr b w 𝒰 R) := isClosed_of_closure_subset fun ψ m => by
  have s : SupportedInSlab R ψ := fun z l =>
    closure_minimal (t := {ψ : Z →ᵇ ℝ | ψ z = 0}) (fun χ (m : χ ∈ quiet Fr b w 𝒰 R) => m.1 z l) (isClosed_eq (by fun_prop) continuous_const) m
  refine ⟨s, fun ε e => ?_⟩
  obtain ⟨η, p, small⟩ := w.small (half_pos e)
  obtain ⟨δ, p, near⟩ := (mean_near pos le R p).exists_gt
  obtain ⟨χ, m, d⟩ := Metric.mem_closure_iff.1 m δ p
  filter_upwards [top (eventually_all.2 fun j => (w.tendsto_position j).eventually near), m.2 _ (half_pos e)] with L near l
  have := small L _ fun j => near j ψ.continuous χ.continuous s m.1 fun z => (ψ.dist_coe_le_dist z).trans d.le
  simp only [mul_sub, Finset.sum_sub_distrib] at this
  rw [← farMean, ← farMean, abs_lt] at this
  linarith

theorem tendsto_average (c : Continuous φ) (k : HasCompactSupport φ) (h : ∀ g : Z.ker, ∀ᶠ L in 𝒰, mean Fr b (w.far L (Z.shift g φ)) ≤ 1 / 3) :
    ∀ ε > 0, ∀ᶠ L in 𝒰, farMean Fr b w (fun z => ∫ g, φ (Z.real (Z.pos z) * g) ∂haar Z) L ≤ 1 / 3 + ε := by
  obtain ⟨R, slab⟩ := exists_supportedInSlab k
  obtain ⟨C, bound⟩ := c.bounded_above_of_compact_support k
  obtain ⟨f, eq⟩ : ∃ f : Z.ker → Z →ᵇ ℝ, ∀ g, ⇑(f g) = Z.shift g φ := ⟨fun g => .ofNormedAddCommGroup (Z.shift g φ) (by fun_prop) C fun _ => bound _, fun _ => rfl⟩
  have i : Integrable f (haar Z) := Zeros.integrable_haar <| Metric.continuous_iff.2 fun g ε e => by
    obtain ⟨δ, p, u⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) _ (half_pos e)
    refine ⟨δ, p, fun g' l => ((BoundedContinuousFunction.dist_le (half_pos e).le).2 fun z => ?_).trans_lt (half_lt_self e)⟩
    rw [eq, eq]; exact (u (by rwa [dist_mul_left, dist_inv_inv])).le
  have mem g : f g ∈ quiet Fr b w 𝒰 R := by
    rw [quiet, Set.mem_ofPred_eq, eq]
    exact ⟨fun z l => slab _ (by simpa), fun ε e => (h g).mono fun L l =>
      le_add_of_le_of_nonneg ((mean_far pos w (continuous_shift c _) (compact_shift k _) L).ge.trans l) e.le⟩
  have e : ⇑(∫ g, f g ∂haar Z) = fun z => ∫ g, φ (Z.real (Z.pos z) * g) ∂haar Z := funext fun z => by
    have := (BoundedContinuousFunction.evalCLM ℝ z).integral_comp_comm i
    simp only [BoundedContinuousFunction.evalCLM_apply, eq] at this
    rw [← this, ← integral_inv_eq_self, ← integral_mul_left_eq_self (fun g : Z.ker => φ (Z.real (Z.pos z) * g)) (Zeros.toKer Z z)]
    simp [Zeros.coe_toKer, ← mul_assoc, Flow.shift]
  rw [← e]
  exact ((convex_graphAverage_set pos w R).integral_mem (isClosed_graphAverage_set pos le w top R) (.of_forall mem) i).2

end

def Persists (b : Place F → ℝ) : Prop := ∃ y m : ℝ, 1 ≤ m ∧ ∀ ⦃u⦄, Continuous u → HasCompactSupport u →
  Tendsto (fun x => window (fun v : DegOne F => b v) u x + window (fun v : DegOne F => b v) u (x + y)) atTop (𝓝 (m * ∫ t, u t))

theorem IsSmall.not_persists (h : IsSmall b) (le : ∀ v, |b v| ≤ B) : ¬Persists b := by
  rintro ⟨r, m, one, t⟩
  obtain ⟨Z, Fr, w, φ, 𝒰, pos, c, k, total, _, top, h⟩ := h |r|
  let u t := ∫ g, φ (Z.real t * g) ∂haar Z
  have cont : Continuous u := Zeros.continuous_mean (by fun_prop)
  obtain ⟨R, slab⟩ := exists_supportedInSlab k
  have compact : HasCompactSupport u := .intro (isCompact_closedBall 0 R) fun t n => by simp [u, fun g : Z.ker => slab (Z.real t * g) (by simpa using n)]
  have small y (l : |y| ≤ |r|) : ∀ᶠ L in 𝒰, ∑ j, w.c L j * (window (fun v : DegOne F => b v) (u ·) ((j.1 + 1) * L + y)).re ≤ 1 / 3 + 1 / 9 := by
    refine (tendsto_average pos le w top (continuous_shift c (Z.real y)) (compact_shift k _)
      (fun g => by simpa only [Flow.shift_shift] using h (Z.real y * g) (by simpa)) (1 / 9) (by simp)).mono fun L => le_of_eq_of_le <| .symm <|
        Finset.sum_congr rfl fun j _ => congrArg _ (.trans ?_ (by simpa using mean_product (b := b) pos compact (one_mem _) ((j.1 + 1) * L + y)))
    congr 1; ext z
    refine integral_congr_ae (.of_forall fun g => congrArg φ ?_)
    rw [← Z.real_neg y, ← Z.real_comm, ← mul_assoc, ← Z.real_add]
    congr 2; simp; ring
  have t := (Complex.continuous_re.tendsto _).comp (t (u := (u ·)) (by fun_prop) (compact.comp_left Complex.ofReal_zero))
  have := le_of_tendsto ((w.tendsto t).mono_left top) <| ((small 0 (by simp)).and (small r le_rfl)).mono fun L l =>
    le_of_eq_of_le (by simp [mul_add, Finset.sum_add_distrib]) (add_le_add l.1 l.2)
  rw [Zeros.integral_split (c.integrable_of_hasCompactSupport k)] at total
  rw [integral_complex_ofReal, total] at this
  norm_num at this; linarith

theorem mean_square_le (pos : ∀ v, Z.pos (Fr v) = Real.log (pnorm v.1)) (k : HasCompactSupport φ) (p : 0 ≤ φ) (c : ℝ) :
    mean Fr (b ^ 2) φ ≤ mean Fr (fun v => (b v - c) ^ 2) φ + 2 * c * mean Fr b φ :=
  hasSum_le (fun v => by
    have : 0 ≤ classMean φ (Fr v) := integral_nonneg fun g => p (g * Fr v * g⁻¹)
    have : 0 ≤ Real.log (pnorm v.1) / pnorm v.1 * c ^ 2 * classMean φ (Fr v) := by positivity
    rw [Pi.pow_apply]; linarith) (summable_mean pos k _).hasSum ((summable_mean pos k _).hasSum.add ((summable_mean pos k _).hasSum.mul_left _))

end FormsAsCovers.Close
