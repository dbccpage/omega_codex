import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.HolomorphyStrip
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Places}

def ser (a : B.P → ℂ) (ζ : ℂ) : ℂ := ∑' p, a p * (nm p : ℂ) ^ (-ζ)

theorem npow_le (hB : ∀ p : B.P, 1 ≤ nm p) (p : B.P) {x : ℝ} {ζ : ℂ} (h : x ≤ ζ.re) :
    ‖(nm p : ℂ) ^ (-ζ)‖ ≤ (nm p : ℝ) ^ (-x) := by
  rw [Complex.norm_natCast_cpow_of_pos (by have := hB p; omega), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB p) (by linarith)

theorem term_le (hB : ∀ p : B.P, 1 ≤ nm p) (a : B.P → ℂ) (p : B.P) {x : ℝ} {ζ : ℂ} (h : x ≤ ζ.re) :
    ‖a p * (nm p : ℂ) ^ (-ζ)‖ ≤ ‖a p‖ * (nm p : ℝ) ^ (-x) := by
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (npow_le hB p h) (norm_nonneg _)

theorem ser_summable (hB : ∀ p : B.P, 1 ≤ nm p) (a : B.P → ℂ) {x : ℝ}
    (hs : Summable fun p => ‖a p‖ * (nm p : ℝ) ^ (-x)) {ζ : ℂ} (h : x ≤ ζ.re) :
    Summable fun p => a p * (nm p : ℂ) ^ (-ζ) :=
  Summable.of_norm_bounded hs fun p => term_le hB a p h

theorem ser_bd (hB : ∀ p : B.P, 1 ≤ nm p) (a : B.P → ℂ) {x : ℝ}
    (hs : Summable fun p => ‖a p‖ * (nm p : ℝ) ^ (-x)) {ζ : ℂ} (h : x ≤ ζ.re) :
    ‖ser a ζ‖ ≤ ∑' p, ‖a p‖ * (nm p : ℝ) ^ (-x) :=
  tsum_of_norm_bounded hs.hasSum fun p => term_le hB a p h

theorem npow_cont (p : B.P) (hp : 1 ≤ nm p) : Continuous fun ζ : ℂ => (nm p : ℂ) ^ (-ζ) :=
  continuous_neg.const_cpow (Or.inl (by exact_mod_cast (show nm p ≠ 0 by omega)))

theorem ser_cont (hB : ∀ p : B.P, 1 ≤ nm p) (a : B.P → ℂ) {x : ℝ}
    (hs : Summable fun p => ‖a p‖ * (nm p : ℝ) ^ (-x)) : ContinuousOn (ser a) {ζ | x ≤ ζ.re} :=
  continuousOn_tsum (fun p => (continuous_const.mul (npow_cont p (hB p))).continuousOn) hs
    fun p _ hζ => term_le hB a p hζ

theorem ser_diff (hB : ∀ p : B.P, 1 ≤ nm p) (a : B.P → ℂ) {x : ℝ}
    (hs : Summable fun p => ‖a p‖ * (nm p : ℝ) ^ (-x)) (U : Set ℂ) (hU : IsOpen U)
    (hUx : ∀ ζ ∈ U, x ≤ ζ.re) : DifferentiableOn ℂ (ser a) U := by
  refine differentiableOn_tsum_of_summable_norm hs (fun p => ?_) hU fun p ζ hζ => term_le hB a p (hUx ζ hζ)
  refine (DifferentiableOn.const_cpow (differentiableOn_neg U) (Or.inl ?_)).const_mul _
  exact_mod_cast (show nm p ≠ 0 by have := hB p; omega)

theorem strip_open (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

end ArtinGaloisProofs.BlockClearingProof
