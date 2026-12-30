import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.SummableMajorant
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

def EulerProductExponent (i : W.Fam) (c : B.P → ℂ) (g : W.K) : ℂ := ∑' p, c p * W.x i p g - pr c c / 2

theorem eulerProduct_eq_exp_eulerProductExponent (i : W.Fam) (c : B.P → ℂ) (g : W.K) : W.NormalizedExponentialFunction i c g = exp (EulerProductExponent W i c g) := rfl

theorem sq_summable {ω : B.P → ℝ} (hω : Summable ω) (hω0 : ∀ p, 0 ≤ ω p) : Summable fun p => ω p * ω p :=
  Summable.of_nonneg_of_le (fun p => mul_nonneg (hω0 p) (hω0 p))
    (fun p => mul_le_mul_of_nonneg_right (hω.le_tsum p fun q _ => hω0 q) (hω0 p)) (hω.mul_left _)

theorem summable_coeff_mul_coordinate (i : W.Fam) {ω : B.P → ℝ} (hω : Summable ω) (c : B.P → ℂ) (hc : ∀ p, ‖c p‖ ≤ ω p)
    (g : W.K) : Summable fun p => c p * W.x i p g :=
  Summable.of_norm_bounded (hω.mul_right ((W.N : ℝ) + 1)) fun p => by
    rw [norm_mul]; exact mul_le_mul (hc p) (ArtinGaloisProofs.A6Poly.x_norm W i p g) (norm_nonneg _) ((norm_nonneg _).trans (hc p))

theorem cc_summable {ω : B.P → ℝ} (hω : Summable ω) (hω0 : ∀ p, 0 ≤ ω p) (hωb : ∀ p, ω (bar p) = ω p)
    (c c' : B.P → ℂ) (hc : ∀ p, ‖c p‖ ≤ ω p) (hc' : ∀ p, ‖c' p‖ ≤ ω p) :
    Summable fun p => c p * c' (bar p) :=
  Summable.of_norm_bounded (sq_summable hω hω0) fun p => by
    rw [norm_mul]; exact mul_le_mul (hc p) ((hc' (bar p)).trans (hωb p).le) (norm_nonneg _) (hω0 p)

theorem Ex_bound (i : W.Fam) {ω : B.P → ℝ} (hω : Summable ω) (hω0 : ∀ p, 0 ≤ ω p)
    (hωb : ∀ p, ω (bar p) = ω p) (c : B.P → ℂ) (hc : ∀ p, ‖c p‖ ≤ ω p) (g : W.K) :
    ‖EulerProductExponent W i c g‖ ≤ (∑' p, ω p) * ((W.N : ℝ) + 1) + (∑' p, ω p * ω p) / 2 := by
  unfold EulerProductExponent
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine tsum_of_norm_bounded (hω.hasSum.mul_right _) fun p => ?_
    rw [norm_mul]; exact mul_le_mul (hc p) (ArtinGaloisProofs.A6Poly.x_norm W i p g) (norm_nonneg _) ((norm_nonneg _).trans (hc p))
  · rw [norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine tsum_of_norm_bounded (sq_summable hω hω0).hasSum fun p => ?_
    rw [norm_mul]; exact mul_le_mul (hc p) ((hc (bar p)).trans (hωb p).le) (norm_nonneg _) (hω0 p)

theorem Ex_diff (i : W.Fam) {ω d : B.P → ℝ} (hω : Summable ω) (hω0 : ∀ p, 0 ≤ ω p)
    (hωb : ∀ p, ω (bar p) = ω p) (Ω : ℝ) (hΩ0 : 0 ≤ Ω) (hΩ : ∀ p, ω p ≤ Ω) (hd : Summable d) (hd0 : ∀ p, 0 ≤ d p)
    (hdb : ∀ p, d (bar p) = d p) (c c' : B.P → ℂ) (hc : ∀ p, ‖c p‖ ≤ ω p) (hc' : ∀ p, ‖c' p‖ ≤ ω p)
    (hcc : ∀ p, ‖c p - c' p‖ ≤ d p) (g : W.K) :
    ‖EulerProductExponent W i c g - EulerProductExponent W i c' g‖ ≤ ((W.N : ℝ) + 1 + Ω) * ∑' p, d p := by
  have e : EulerProductExponent W i c g - EulerProductExponent W i c' g = ∑' p, (c p - c' p) * W.x i p g -
      (∑' p, (c p * c (bar p) - c' p * c' (bar p))) / 2 := by
    unfold EulerProductExponent pr
    rw [Summable.tsum_sub (cc_summable hω hω0 hωb c c hc hc) (cc_summable hω hω0 hωb c' c' hc' hc')]
    simp_rw [sub_mul]
    rw [Summable.tsum_sub (summable_coeff_mul_coordinate W i hω c hc g) (summable_coeff_mul_coordinate W i hω c' hc' g)]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑' p, (c p - c' p) * W.x i p g‖ ≤ (∑' p, d p) * ((W.N : ℝ) + 1) := by
    refine tsum_of_norm_bounded (hd.hasSum.mul_right _) fun p => ?_
    rw [norm_mul]; exact mul_le_mul (hcc p) (ArtinGaloisProofs.A6Poly.x_norm W i p g) (norm_nonneg _) (hd0 p)
  have h2 : ‖(∑' p, (c p * c (bar p) - c' p * c' (bar p))) / 2‖ ≤ Ω * ∑' p, d p := by
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hs : HasSum (fun p => 2 * Ω * d p) (2 * Ω * ∑' p, d p) := hd.hasSum.mul_left _
    refine (tsum_of_norm_bounded hs fun p => ?_).trans (le_of_eq (by ring))
    have ex : c p * c (bar p) - c' p * c' (bar p) = (c p - c' p) * c (bar p) + c' p * (c (bar p) - c' (bar p)) := by
      ring
    rw [ex]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 : ‖c (bar p)‖ ≤ Ω := (hc (bar p)).trans (hΩ _)
    have a2 : ‖c' p‖ ≤ Ω := (hc' p).trans (hΩ _)
    have a3 : ‖c (bar p) - c' (bar p)‖ ≤ d p := (hcc (bar p)).trans (hdb p).le
    nlinarith [hcc p, norm_nonneg (c p - c' p), norm_nonneg (c (bar p)), norm_nonneg (c' p),
      norm_nonneg (c (bar p) - c' (bar p)), hd0 p, mul_le_mul (hcc p) a1 (norm_nonneg _) (hd0 p),
      mul_le_mul a2 a3 (norm_nonneg _) hΩ0]
  nlinarith [h1, h2]

theorem exp_lip (z w : ℂ) (R : ℝ) (hw : ‖w‖ ≤ R) (hzw : ‖z - w‖ ≤ 1) :
    ‖exp z - exp w‖ ≤ 2 * Real.exp R * ‖z - w‖ := by
  have e : exp z - exp w = exp w * (exp (z - w) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; ring_nf
  rw [e, norm_mul]
  have h1 : ‖exp w‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw)
  have h2 := Complex.norm_exp_sub_one_le hzw
  nlinarith [norm_nonneg (exp w), norm_nonneg (exp (z - w) - 1), Real.exp_pos R, norm_nonneg (z - w)]

end ArtinGaloisProofs.FactorizationOverPlaces
