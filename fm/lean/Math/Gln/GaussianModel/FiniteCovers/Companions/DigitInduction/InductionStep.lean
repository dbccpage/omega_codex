import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Means
import Gln.GaussianModel.Foundations.Motives.Boxes.Comparison

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Box Filter MeasureTheory Set Real
open Integers (window placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) {Y Y' : Z → L.SubspaceFlag}
  {R : L.SubspaceFlag} {δ h ξ P : ℝ}

def moved (v : L.Place) (a : ℝ) (y : L.SubspaceFlag) : GroupSeminorm (Aut L) where
  toFun τ := rampDist v a (τ • y) y
  map_one' := by simp
  mul_le' τ τ' := by grw [rampDist_triangle _ _ _ (τ • y), mul_smul, rampDist_aut, add_comm]
  inv' τ := by rw [← rampDist_aut _ _ τ, smul_inv_smul, rampDist_comm]

theorem moved_apply (v a) (y : L.SubspaceFlag) (τ) : moved v a y τ = rampDist v a (τ • y) y := rfl

theorem moved_le (v a) (y y' : L.SubspaceFlag) (τ) : moved v a y τ ≤ d2 (τ • y') y' + 2 * rampDist v a y y' := by
  linarith [moved_apply v a y τ, rampDist_triangle v a (τ • y) (τ • y') y, rampDist_triangle v a (τ • y') y' y, rampDist_aut v a τ y y',
    rampDist_comm v a y y', rampDist_le_l2Dist v a (τ • y') y']

theorem mid_le_aut (v a) (y y' w : L.SubspaceFlag) (τ : Aut L) :
    midRampPairing v a y y' w ≤ midRampPairing v a y y' (τ • w) + (moved v a y τ + moved v a y' τ) / 2 * ‖w‖ := by
  have e : ‖τ • w‖ = ‖w‖ := by simp
  have := le_of_abs_le (abs_midRampPairing_sub_left v a (τ • y) (τ • y') y y' (τ • w))
  rwa [midRampPairing_aut, e, sub_le_iff_le_add'] at this

def mid (Y : Z → L.SubspaceFlag) (w : L.SubspaceFlag) (h : ℝ) (z : Z) (ω : PrimePlace L) : ℝ := midRampPairing ω.2 (D.thick h (Z.pos z) ω) (Y z) (Y (z * T.θ ω)) w

def spread (Y : Z → L.SubspaceFlag) (m : ℕ) (h : ℝ) (z : Z) (ω : PrimePlace L) : ℝ :=
  ∑ i ∈ .range m, rampDist ω.2 (D.thick h (Z.pos z) ω) (Y (z * T.θ ω)) (Y (z * T.θ ω ^ (i + 1)))

theorem spread_nonneg (m z ω) : 0 ≤ spread T Y m h z ω := Finset.sum_nonneg fun _ _ => rampDist_nonneg ..

theorem le_spread {i m} (l : i < m) (z ω) : rampDist ω.2 (D.thick h (Z.pos z) ω) (Y (z * T.θ ω)) (Y (z * T.θ ω ^ (i + 1))) ≤ spread T Y m h z ω :=
  Finset.single_le_sum (f := fun i => rampDist _ _ _ (Y (z * T.θ ω ^ (i + 1)))) (fun _ _ => rampDist_nonneg ..) (Finset.mem_range.2 l)

section
variable {α : Type*} [MeasurableSpace α] {z : α → Z} {ω : α → PrimePlace L}

@[fun_prop] theorem bddReal_mid (b : BddFlags Y) (i : Measurable z) (j : Measurable ω) : BddReal fun x => mid T Y R h (z x) (ω x) := by
  unfold mid; fun_prop

@[fun_prop] theorem bddReal_spread (m) (b : BddFlags Y) (i : Measurable z) (j : Measurable ω) : BddReal fun x => spread T Y m h (z x) (ω x) :=
  FiniteCoverTheory.Averages.bddReal_sum fun _ => by fun_prop

end

theorem sqrt_le_tangent {x : ℝ} (q : 0 ≤ x) (p : 0 < δ) : √x ≤ δ + x / δ / 4 :=
  sqrt_le_iff.2 ⟨by positivity, le_of_eq_of_le (by field_simp) (four_mul_le_sq_add _ _)⟩

structure Lifts (Y Y' : Z → L.SubspaceFlag) (R : L.SubspaceFlag) (δ : ℝ) : Prop where
  pos : 0 < δ
  left : BddFlags Y
  right : BddFlags Y'
  apart : ∃ S, R.In (On Sᶜ ·) ∧ ∀ z, (Y' z).In (On S ·)
  nonneg (z) : 0 ≤ pair (Y z) R
  near (z) : d2 (Y z + (4 : ℝ) • R) (Y' z + (4 : ℝ) • R) ≤ 5 * δ + 2 * (pair (Y z) R / δ)

theorem lifts {m m' : Unit → Z → L.SubspaceFlag} {S} (price) (p : 0 < δ) (b : ∀ i, BddFlags (m i)) (b' : ∀ i, BddFlags (m' i)) (n : R.In (Neutral ·))
    (o : ∀ ζ, (m' () ζ).In (On S ·)) (o' : R.In (On Sᶜ ·)) (q : ∀ ζ, 0 ≤ pair (m () ζ) R) (l : ∀ ζ ∈ unitBand Z 0, d2 (m () ζ + R) (m' () ζ + R) ≤ δ) :
    Lifts (T.mixed (unitLoads Z price) m 0) (T.mixed (unitLoads Z price) m' 0) R δ := by
  have w (z) := T.weigh_nonneg (f := fun i ζ => pair (m i ζ) R) (unitLoads Z price) z fun _ _ ζ _ => q ζ
  have nonneg (z) := (w z).trans (T.le_pair_mixed _ b 0 z n)
  refine ⟨p, T.bddFlags_mixed _ b measurable_const measurable_id, T.bddFlags_mixed _ b' measurable_const measurable_id,
    ⟨S, o', fun z => T.on_mixed _ b' 0 z fun _ _ => o⟩, nonneg, fun z => ?_⟩
  have four := (burden_unitLoads (T := T) price z).trans_le (window_real_le _); have zero := T.burden_nonneg (unitLoads Z price) z
  have key := T.d2_le_given (unitLoads Z price) b 0 z b' n (fun _ _ => o) o'
  have := nonneg z
  grw [← w z, sub_zero, T.weigh_le (B := δ) _ z (fun i => ((b i).add (.const _)).d2 ((b' i).add (.const _)))
    fun _ _ ζ h => l ζ (mem_of_indicator_ne_zero (f := fun _ => (1 : ℝ)) h)] at key
  generalize T.burden _ z = t at *
  rw [← add_sub_cancel t 4]; simp only [← Boxes.add_smul_add_smul _ _ zero (sub_nonneg.2 four)]
  grw [d2_add_add_le, d2_self, key, four, sqrt_le_tangent (by positivity) p]; exact le_of_eq (by ring)

namespace Lifts
variable (l : Lifts Y Y' R δ)
include l

theorem le_mid (z ω) : pair (Y z) R + pair (Y (z * T.θ ω)) R ≤ 2 * mid T Y R h z ω :=
  (add_le_add (pair_le_rampPairing ..) (pair_le_rampPairing ..)).trans (le_midRampPairing ..)

theorem defect_le (blind : ∫ z in unitBand Z ξ, ∫ ω, mid T Y R h z ω ∂window D 1 P ≤ δ ^ 2) : defect T Y h ξ P ≤ defect T Y' h ξ P + 56 * δ := by
  obtain ⟨p, b, b', ⟨S, o', o⟩, nonneg, near⟩ := id l
  refine mean_le (fun z => (∫ ω, rampDist ω.2 (D.thick h (Z.pos z) ω) (Y' z) (Y' (z * T.θ ω)) ∂window D 1 P) +
    12 * ((∫ ω, mid T Y R h z ω ∂window D 1 P) / δ) + 4 * (11 * δ)) (.of_forall fun z => mean_le
      (fun ω => rampDist ω.2 (D.thick h (Z.pos z) ω) (Y' z) (Y' (z * T.θ ω)) + 12 * (mid T Y R h z ω / δ) + 11 * δ) (.of_forall fun ω => ?_) ?_) ?_
  · have m := l.le_mid T (h := h) z ω; have n := nonneg z; have n' := nonneg (z * T.θ ω)
    unfold mid at m ⊢; generalize D.thick h (Z.pos z) ω = a at *; generalize z * T.θ ω = z' at *
    have k := le_sqrt_of_sq_le (sq_rampDist_sub_le ω.2 a (y := Y z) (y' := Y z') (R := (4 : ℝ) • R)
      (by rw [pair_smul_right _ _ (by simp)]; positivity) (by rw [pair_smul_right _ _ (by simp)]; positivity))
    grw [midRampPairing_smul_right _ _ _ _ _ (by simp), sqrt_le_tangent (by linarith) p, rampDist_triangle _ _ (Y z + _) (Y' z + (4 : ℝ) • R),
      rampDist_triangle _ _ (Y' z + _) (Y' z' + (4 : ℝ) • R), rampDist_add_apart _ _ (o z) (o z') (o'.smul (isLat_class _) _),
      rampDist_le_l2Dist _ _ (Y z + _), rampDist_le_l2Dist _ _ (Y' z' + _), near, d2_comm, near] at k
    have := div_le_div_of_nonneg_right m p.le
    simp only [add_div, mul_div_assoc] at k this; linarith
  · linear; grw [mass_le]; linarith
  · linear; grw [blind]; unfold defect; field_simp; linarith

theorem norm_le {a a' : ℝ} (four : ∀ z, ‖Y z‖ ≤ 4 ∧ ‖Y' z‖ ≤ 4) (zero : R.mean = 0) (heavy : 1 / 2 ≤ (window D 1 P).real univ)
    (blind : ∫ z in unitBand Z ξ, ∫ ω, mid T Y R h z ω ∂window D 1 P ≤ δ ^ 2) (e : ∫ z in unitBand Z ξ, |‖Y z‖ ^ 2 - a| ≤ δ)
    (e' : ∫ z in unitBand Z ξ, |‖Y' z‖ ^ 2 - a'| ≤ δ) : |a - a'| ≤ (106 + 104 * ‖R‖ + 32 * δ) * δ := by
  obtain ⟨p, b, b', ⟨S, o', o⟩, nonneg, near⟩ := id l
  have := Flag.norm_nonneg R
  have small : ∫ z in unitBand Z ξ, pair (Y z) R ≤ 4 * δ ^ 2 := by
    refine mean_le (fun z => 4 * ∫ ω, mid T Y R h z ω ∂window D 1 P) (.of_forall fun z => ?_) (by linear; gcongr)
    have := mean_mono (μ := window D 1 P) (f := fun _ => pair (Y z) R) (g := fun ω => 2 * mid T Y R h z ω)
      (.of_forall fun ω => le_of_add_le_of_nonneg_left (l.le_mid T z ω) (nonneg _))
    linear at this; nlinarith [nonneg z]
  have := mean_mono (μ := volume.restrict (unitBand Z ξ)) (f := fun _ => |a - a'|)
    (g := fun z => |‖Y z‖ ^ 2 - a| + |‖Y' z‖ ^ 2 - a'| + 8 * pair (Y z) R + (8 + 8 * ‖R‖) * (5 * δ + 2 * (pair (Y z) R / δ))) (.of_forall fun z => by
      have k : |‖Y z + (4 : ℝ) • R‖ ^ 2 - ‖Y' z + (4 : ℝ) • R‖ ^ 2| ≤ (8 + 8 * ‖R‖) * (5 * δ + 2 * (pair (Y z) R / δ)) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _))]
        refine mul_le_mul ?_ ((abs_norm_sub_le ..).trans (near z)) (abs_nonneg _) (by positivity)
        grw [Flag.norm_add_le, Flag.norm_add_le, Flag.norm_smul _ (by simp), (four z).1, (four z).2]; linarith
      have i : pair (Y' z) R = 0 := by rw [(factors_on disjoint_compl_right).pair_eq (o z) o', zero, mul_zero]
      simp only [Flag.norm_add_sq, pair_smul_right _ _ (show (0 : ℝ) ≤ 4 by simp), i] at k
      have := nonneg z; grind)
  linear at this; grw [this, e, e', small]; field_simp; linarith

end Lifts
end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
