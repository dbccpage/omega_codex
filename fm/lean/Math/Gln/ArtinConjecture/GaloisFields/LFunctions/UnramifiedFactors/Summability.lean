import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.ResidueSplitting
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.ExponentialSeries
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {B : Base}

theorem nm_cast_pos (hax : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (0 : ℝ) < (nm p : ℝ) :=
  primeNorm_pos_of_one_lt_card p (by have := hax.1 (pl p); omega)

theorem norm_sh_ax (hax : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) :=
  norm_sh a u p (by have := hax.1 (pl p); omega)

theorem rpow_sq' (x y : ℝ) (hx : 0 < x) : (x ^ (-y)) ^ 2 = x ^ (-(2 * y)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

theorem summable_off_hermitianTerm (hax : B.toPlaces.HasBoundedNormMultiplicity) (S : Finset B.V) (a : B.P → ℂ)
    (hs : ∀ x : ℝ, 0 < x → Summable (fun p => ‖sh (off S a) x p‖ ^ 2)) (z : ℂ) (hz : 0 < z.re) :
    Summable (fun p => if pl p ∈ S then 0 else sh a z p * conj (a p)) := by
  refine Summable.of_norm_bounded (hs (z.re / 2) (by linarith)) (fun p => ?_)
  have hn := nm_cast_pos hax p
  by_cases hp : pl p ∈ S
  · rw [if_pos hp, norm_zero]; positivity
  · rw [if_neg hp, norm_mul, Complex.norm_conj, norm_sh_ax hax, norm_sh_ax hax]
    have e : off S a p = a p := by unfold off; rw [if_neg hp]
    rw [e, Complex.ofReal_re, mul_pow, rpow_sq' _ _ hn]
    have e2 : -(2 * (z.re / 2)) = -z.re := by ring
    rw [e2]; apply le_of_eq; ring

theorem am_gm (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]

theorem summable_comp_bar (f : B.P → ℝ) (hf : Summable f) : Summable (fun p => f (bar p)) := by
  have hinv : Function.Involutive (bar : B.P → B.P) := bar_bar
  exact (Equiv.summable_iff hinv.toPerm).mpr hf

theorem summable_off_quadraticTerm (hax : B.toPlaces.HasBoundedNormMultiplicity) (S : Finset B.V) (a : B.P → ℂ)
    (hs : ∀ x : ℝ, 0 < x → Summable (fun p => ‖sh (off S a) x p‖ ^ 2)) (u : ℂ) (hu : 0 < u.re) :
    Summable (fun p => if pl p ∈ S then 0 else sh a u p * sh a u (bar p)) := by
  have h1 := hs u.re hu
  have h2 := summable_comp_bar _ h1
  refine Summable.of_norm_bounded ((h1.add h2).div_const 2) (fun p => ?_)
  by_cases hp : pl p ∈ S
  · rw [if_pos hp, norm_zero]; positivity
  · have hp' : pl (bar p) ∉ S := by rw [place_conjugate₂]; exact hp
    rw [if_neg hp, norm_mul]
    have e1 : ‖sh (off S a) (u.re : ℂ) p‖ = ‖sh a u p‖ := by
      rw [norm_sh_ax hax, norm_sh_ax hax, Complex.ofReal_re]; unfold off; rw [if_neg hp]
    have e2 : ‖sh (off S a) (u.re : ℂ) (bar p)‖ = ‖sh a u (bar p)‖ := by
      rw [norm_sh_ax hax, norm_sh_ax hax, Complex.ofReal_re]; unfold off; rw [if_neg hp']
    rw [e1, e2]
    exact am_gm _ _

theorem summable_off_linearTerm (hax : B.toPlaces.HasBoundedNormMultiplicity) (S : Finset B.V) (a : B.P → ℂ)
    (hs : ∀ x : ℝ, 0 < x → Summable (fun p => ‖sh (off S a) x p‖ ^ 2)) (u : ℂ) (hu : 1 / 2 < u.re) :
    Summable (fun p => if pl p ∈ S then 0 else mu p * sh a u p / (Real.sqrt (deg p) : ℂ)) := by
  set x : ℝ := (u.re - 1 / 2) / 2 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have h1 := hs x hx0
  have h2 : Summable (fun p : B.P => (nm p : ℝ) ^ (-(2 * (u.re - x)))) :=
    ArtinGaloisProofs.SpectralSideMean.summable_primeNorm_rpow_neg_of_one_lt hax _ (by rw [hx]; linarith)
  refine Summable.of_norm_bounded ((h1.add h2).div_const 2) (fun p => ?_)
  have hn := nm_cast_pos hax p
  by_cases hp : pl p ∈ S
  · rw [if_pos hp, norm_zero]; positivity
  · rw [if_neg hp, norm_div, norm_mul]
    have hb1 : ‖mu p‖ * ‖sh a u p‖ / ‖(Real.sqrt (deg p) : ℂ)‖ ≤ ‖sh a u p‖ := by
      calc _ ≤ ‖mu p‖ * ‖sh a u p‖ := div_le_self (by positivity) (sqrt_deg_norm p)
        _ ≤ 1 * ‖sh a u p‖ := mul_le_mul_of_nonneg_right (mu_norm p) (norm_nonneg _)
        _ = _ := one_mul _
    refine hb1.trans ?_
    have e1 : ‖sh (off S a) (x : ℂ) p‖ = ‖a p‖ * (nm p : ℝ) ^ (-x) := by
      rw [norm_sh_ax hax, Complex.ofReal_re]; unfold off; rw [if_neg hp]
    rw [e1, norm_sh_ax hax]
    have e2 : (nm p : ℝ) ^ (-u.re) = (nm p : ℝ) ^ (-x) * (nm p : ℝ) ^ (-(u.re - x)) := by
      rw [← Real.rpow_add hn]; congr 1; ring
    rw [e2, ← rpow_sq' _ _ hn, ← mul_assoc]
    exact am_gm _ _

end ArtinGaloisProofs.MeanTestUnramified
