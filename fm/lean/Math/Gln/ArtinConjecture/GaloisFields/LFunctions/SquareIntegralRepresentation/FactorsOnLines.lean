import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.TransferIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.Statement
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.TrivialBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false
section world
variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ)
  (j : ℤ) (e₄ : ℝ)

def side (y' : ℝ) (u : ℂ) : Side B.toPlaces (LineParameters h) where
  G0 := ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u
  T0 := ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u
  Tφ0 := ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u
  Tψ0 := ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u
  G := ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u
  F := ArtinGalois.MonomialIntegralShift.φp W i y' u
  T := ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u
  Tφ := ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u
  Tψ := ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u

theorem az_apply_eq_sum_conj_off_dt (z : Fin h → ℂ) (p : B.P) :
    az W ψ z p = ∑ a, conj (off W.S (dt B (ψ a)) (bar p)) * (nm p : ℂ) ^ (-(z a)) := by
  unfold az; rw [Finset.sum_apply]; rfl

theorem Θφ_apply (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) :
    ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p = W.φ p * (nm p : ℂ) ^ (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) *
      (1 - (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)) := by
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θφ, Pi.sub_apply, sh]; ring

theorem Θψ_apply (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) :
    ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t p = az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t) p * (nm p : ℂ) ^ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) *
      (1 - (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)) := by
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θψ, Pi.sub_apply, sh, neg_neg]; ring

theorem Θ_apply (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) :
    ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p = ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p + ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t p := rfl

theorem φp_apply (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) :
    ArtinGalois.MonomialIntegralShift.φp W i y' u t p = W.φ p * (nm p : ℂ) ^ (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) := rfl

theorem cont_lυ (y' : ℝ) (u : ℂ) : Continuous fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t := by
  unfold ArtinGalois.CoefficientwiseIntegralClaims.lυ; fun_prop
theorem cont_lα (y' : ℝ) : Continuous fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t := by
  unfold ArtinGalois.CoefficientwiseIntegralClaims.lα; fun_prop
theorem continuous_lz (y' : ℝ) (a : Fin h) : Continuous fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t a := by
  unfold ArtinGalois.CoefficientwiseIntegralClaims.lz; fun_prop

theorem cast_nm_ne_zero_of_two_le (hn : ∀ p : B.P, 2 ≤ nm p) (p : B.P) : (nm p : ℂ) ≠ 0 := by
  have := hn p; exact_mod_cast (by omega : nm p ≠ 0)

theorem cont_Θφ (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (p : B.P) :
    Continuous fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p := by
  simp only [Θφ_apply]
  have h1 : Continuous fun t : LineParameters h => (nm p : ℂ) ^ (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) :=
    (continuous_const.add (cont_lυ W i y' u)).neg.const_cpow (Or.inl (cast_nm_ne_zero_of_two_le hn p))
  have h2 : Continuous fun t : LineParameters h => (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t) :=
    (cont_lα W i y').neg.const_cpow (Or.inl (cast_nm_ne_zero_of_two_le hn p))
  exact (continuous_const.mul h1).mul (continuous_const.sub h2)

theorem continuous_az_lz (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (p : B.P) :
    Continuous fun t : LineParameters h => az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t) p := by
  simp only [az_apply_eq_sum_conj_off_dt]
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact (continuous_lz W i y' a).neg.const_cpow (Or.inl (cast_nm_ne_zero_of_two_le hn p))

theorem cont_Θψ (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (p : B.P) :
    Continuous fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t p := by
  simp only [Θψ_apply]
  have h1 : Continuous fun t : LineParameters h => (nm p : ℂ) ^ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) :=
    (continuous_const.add (cont_lυ W i y' u)).const_cpow (Or.inl (cast_nm_ne_zero_of_two_le hn p))
  have h2 : Continuous fun t : LineParameters h => (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t) :=
    (cont_lα W i y').neg.const_cpow (Or.inl (cast_nm_ne_zero_of_two_le hn p))
  exact ((continuous_az_lz W i ψ hn y' p).mul h1).mul (continuous_const.sub h2)

theorem cont_Θ (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (p : B.P) :
    Continuous fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p :=
  (cont_Θφ W i hn y' u p).add (cont_Θψ W i ψ hn y' u p)

theorem cont_φp (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (p : B.P) :
    Continuous fun t : LineParameters h => ArtinGalois.MonomialIntegralShift.φp W i y' u t p := by
  simp only [φp_apply]
  have h1 : Continuous fun t : LineParameters h => (nm p : ℂ) ^ (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) :=
    (continuous_const.add (cont_lυ W i y' u)).neg.const_cpow (Or.inl (cast_nm_ne_zero_of_two_le hn p))
  exact continuous_const.mul h1

theorem norm_nm_cpow_eq_rpow_re (hn : ∀ p : B.P, 2 ≤ nm p) (p : B.P) (s : ℂ) : ‖(nm p : ℂ) ^ s‖ = (nm p : ℝ) ^ s.re :=
  ArtinGaloisProofs.A6Triv.norm_nat_cpow _ (hn p) s

theorem re_uυ (y' : ℝ) (u : ℂ) (t : LineParameters h) : (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t).re = y' + W.ι i := by
  simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]

theorem re_lα (y' : ℝ) (t : LineParameters h) : (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t).re = 3 * y' + W.ι i := by
  simp [ArtinGalois.CoefficientwiseIntegralClaims.lα]

theorem re_lineCoordinate_eq (y' : ℝ) (t : LineParameters h) (a : Fin h) : (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t a).re = 2 * y' + 2 * W.ι i := by
  simp [ArtinGalois.CoefficientwiseIntegralClaims.lz]

theorem rpow_le_one' (hn : ∀ p : B.P, 2 ≤ nm p) (p : B.P) {x : ℝ} (hx : x ≤ 0) : (nm p : ℝ) ^ x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast le_trans one_le_two (hn p)) hx

theorem norm_one_sub (hn : ∀ p : B.P, 2 ≤ nm p) (p : B.P) (y' : ℝ) (t : LineParameters h) (hy : 0 ≤ y') (hι : 0 ≤ W.ι i) :
    ‖1 - (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_nm_cpow_eq_rpow_re hn, neg_re, re_lα]
  linarith [rpow_le_one' hn p (x := -(3 * y' + W.ι i)) (by linarith)]

theorem norm_Θφ (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) (hy : 0 ≤ y') (hι : 0 ≤ W.ι i) :
    ‖ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p‖ ≤ 2 * (‖W.φ p‖ * (nm p : ℝ) ^ (-(y' + W.ι i))) := by
  rw [Θφ_apply, norm_mul, norm_mul, norm_nm_cpow_eq_rpow_re hn, neg_re, re_uυ]
  have := norm_one_sub W i hn p y' t hy hι
  have h0 : 0 ≤ ‖W.φ p‖ * (nm p : ℝ) ^ (-(y' + W.ι i)) := by positivity
  nlinarith

theorem norm_az_lz_le (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (t : LineParameters h) (p : B.P) :
    ‖az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t) p‖ ≤ (∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖) * (nm p : ℝ) ^ (-(2 * y' + 2 * W.ι i)) := by
  rw [az_apply_eq_sum_conj_off_dt, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_nm_cpow_eq_rpow_re hn, neg_re, re_lineCoordinate_eq, Complex.norm_conj]

theorem norm_Θψ (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) (hy : 0 ≤ y') (hι : 0 ≤ W.ι i) :
    ‖ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t p‖ ≤ 2 * ((∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖) * (nm p : ℝ) ^ (-(y' + W.ι i))) := by
  rw [Θψ_apply, norm_mul, norm_mul, norm_nm_cpow_eq_rpow_re hn, re_uυ]
  have h1 := norm_az_lz_le W i ψ hn y' t p
  have h2 := norm_one_sub W i hn p y' t hy hι
  have hp : (0 : ℝ) < nm p := by exact_mod_cast (by have := hn p; omega : 0 < nm p)
  have e : (nm p : ℝ) ^ (-(2 * y' + 2 * W.ι i)) * (nm p : ℝ) ^ (y' + W.ι i) = (nm p : ℝ) ^ (-(y' + W.ι i)) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have h0 : 0 ≤ (∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖) := Finset.sum_nonneg fun a _ => norm_nonneg _
  calc ‖az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t) p‖ * (nm p : ℝ) ^ (y' + W.ι i) * ‖1 - (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)‖
      ≤ ((∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖) * (nm p : ℝ) ^ (-(2 * y' + 2 * W.ι i))) * (nm p : ℝ) ^ (y' + W.ι i) * 2 := by
        gcongr
    _ = 2 * ((∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖) * (nm p : ℝ) ^ (-(y' + W.ι i))) := by rw [← e]; ring

theorem norm_φp (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) :
    ‖ArtinGalois.MonomialIntegralShift.φp W i y' u t p‖ = ‖W.φ p‖ * (nm p : ℝ) ^ (-(y' + W.ι i)) := by
  rw [φp_apply, norm_mul, norm_nm_cpow_eq_rpow_re hn, neg_re, re_uυ]

end world
end ArtinGaloisProofs.A6Flat
