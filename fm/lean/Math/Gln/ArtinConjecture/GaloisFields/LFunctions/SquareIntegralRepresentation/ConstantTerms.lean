import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.FactorFamilies
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

def F1 (P : Places) : Finset (I4 P) := {0}
def d1 {P : Places} (_ : I4 P) : ℂ := 1
def s0 {P : Places} (_ : I4 P) : Shape P := 0

theorem separatedWeight_one {P : Places} (A Aφ Aψ A' Aφ' Aψ' : P.P → ℂ) :
    separatedWeight (F1 P) d1 s0 s0 A Aφ Aψ A' Aφ' Aψ' = 1 := by
  unfold separatedWeight F1 d1 s0
  rw [Finset.sum_singleton, mon_zero, mon_zero, map_one, mul_one, mul_one]

theorem coeff_zero_quadraticExpSeries {P : Places} {X : Type} (l : P.P → X → ℂ) : MvPowerSeries.coeff 0 (QuadraticExpSeries l) = 1 := by
  show (∑ k ∈ Finset.range ((0 : P.P →₀ ℕ).sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) •
      MvPowerSeries.coeff 0 ((lin l - (1 / 2 : ℂ) • (quad : MvPowerSeries P.P (X → ℂ))) ^ k)) = 1
  simp

theorem eq_zero_of_dg_eq_zero {P : Places} (μ : P.P →₀ ℕ) (h : dg μ = 0) : μ = 0 := by
  unfold dg at h
  simpa [Finsupp.sum, Finsupp.ext_iff] using h

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₄ : ℝ)

def LineCoefficientwiseIntegral (u : ℂ) : W.Pt i → ℂ :=
  ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u)

theorem V0_eq_quadraticExpSeries : V0 W c i e₂ = QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2 - β W c i e₂ p z := rfl

variable (y' : ℝ) (u u' : ℂ) (L : ℝ) (S : Finset (B.P →₀ ℕ)) (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L)

theorem mom_QG_eq_zero_of_notMem (hF : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) L)
    (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L) :
    ∀ μ ∉ S, monomialMoment volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) μ = 0 := by
  intro μ hμ; rw [hS] at hμ; push Not at hμ; exact hF.2.2.2 μ hμ

theorem K2_eq (hF : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) L)
    (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L) (z : W.Pt i) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
      (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
      (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 1 0) z =
    conj (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t) * LineCoefficientwiseIntegral W c i vdm ψ η j e₂ e₄ u z := by
  have hm : ∀ μ, monomialMoment (volume.prod volume)
      (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
      (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 1 0) μ =
      conj (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t) *
        monomialMoment volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) μ := by
    intro μ
    unfold monomialMoment H0 separatedWeightInitialLines b0
    simp only [separatedWeight_one, mul_one, one_mul, zero_mul, add_zero]
    rw [show (fun t : LineParameters h × LineParameters h => (side W i vdm ψ η j e₄ y' u).G0 t.1 * conj ((side W i vdm ψ η j e₄ y' u').G0 t.2) *
        mono (fun p => (side W i vdm ψ η j e₄ y' u).T0 t.1 p) μ) = fun t =>
        ((side W i vdm ψ η j e₄ y' u).G0 t.1 * mono ((side W i vdm ψ η j e₄ y' u).T0 t.1) μ) *
          conj ((side W i vdm ψ η j e₄ y' u').G0 t.2) by funext t; ring]
    rw [integral_prod_mul (fun t => (side W i vdm ψ η j e₄ y' u).G0 t * mono ((side W i vdm ψ η j e₄ y' u).T0 t) μ)
      (fun t => conj ((side W i vdm ψ η j e₄ y' u').G0 t)), integral_conj, mul_comm]
    rfl
  have h0 := mom_QG_eq_zero_of_notMem W i vdm ψ η j e₄ u L S hF hS
  rw [intS_apply_eq_sum_monomialMoment _ _ _ _ S (fun μ hμ => by rw [hm, h0 μ hμ, mul_zero]), LineCoefficientwiseIntegral, intS_apply_eq_sum_monomialMoment _ _ _ _ S h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hm]; ring

theorem third_kind_term_eq (hF' : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t))
      (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t)) L)
    (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L) (z : W.Pt i) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
      (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
      (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 1) z =
    (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t) *
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) volume (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t))
        (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t)) z := by
  have hm : ∀ μ, monomialMoment (volume.prod volume)
      (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
      (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 1) μ =
      (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t) * monomialMoment volume (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t))
        (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t)) μ := by
    intro μ
    unfold monomialMoment H0 separatedWeightInitialLines b0
    simp only [separatedWeight_one, mul_one, one_mul, zero_mul, zero_add]
    rw [show (fun t : LineParameters h × LineParameters h => (side W i vdm ψ η j e₄ y' u).G0 t.1 * conj ((side W i vdm ψ η j e₄ y' u').G0 t.2) *
        mono (fun p => st ((side W i vdm ψ η j e₄ y' u').T0 t.2) p) μ) = fun t =>
        (side W i vdm ψ η j e₄ y' u).G0 t.1 *
          (conj ((side W i vdm ψ η j e₄ y' u').G0 t.2) * mono (st ((side W i vdm ψ η j e₄ y' u').T0 t.2)) μ) by
        funext t; ring]
    rw [integral_prod_mul (fun t => (side W i vdm ψ η j e₄ y' u).G0 t)
      (fun t => conj ((side W i vdm ψ η j e₄ y' u').G0 t) * mono (st ((side W i vdm ψ η j e₄ y' u').T0 t)) μ)]
    rfl
  have h0 : ∀ μ ∉ S, monomialMoment volume (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t))
      (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t)) μ = 0 := by
    intro μ hμ; rw [hS] at hμ; push Not at hμ; exact hF'.2.2.2 μ hμ
  rw [intS_apply_eq_sum_monomialMoment _ _ _ _ S (fun μ hμ => by rw [hm, h0 μ hμ, mul_zero]), intS_apply_eq_sum_monomialMoment _ _ _ _ S h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hm]; ring

theorem fourth_kind_term_eq_integral_mul_conj (z : W.Pt i) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
      (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
      (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 0) z =
    (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t) * conj (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t) := by
  have hm : ∀ μ, monomialMoment (volume.prod volume)
      (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
      (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 0) μ =
      (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t) * conj (∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t) * 0 ^ dg μ := by
    intro μ
    unfold monomialMoment H0 separatedWeightInitialLines b0
    simp only [separatedWeight_one, mul_one, zero_mul, add_zero]
    rw [show (fun p : B.P => (0 : ℂ)) = fun _ => 0 from rfl, mono_const]
    rw [integral_mul_const, integral_prod_mul (fun t => (side W i vdm ψ η j e₄ y' u).G0 t)
      (fun t => conj ((side W i vdm ψ η j e₄ y' u').G0 t)), integral_conj]
    rfl
  rw [intS_apply_eq_sum_monomialMoment _ _ _ _ {0} (fun μ hμ => by
    rw [hm]
    have : dg μ ≠ 0 := fun e => hμ (Finset.mem_singleton.mpr (eq_zero_of_dg_eq_zero μ e))
    rw [zero_pow this, mul_zero]), Finset.sum_singleton, hm, V0_eq_quadraticExpSeries, coeff_zero_quadraticExpSeries]
  simp [dg]

end world
end ArtinGaloisProofs.A6Flat
