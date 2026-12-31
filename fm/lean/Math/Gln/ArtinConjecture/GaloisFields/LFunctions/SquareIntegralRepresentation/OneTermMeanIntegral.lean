import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.PolynomialMembership
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem intS_quadraticExpSeries_slice (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) {U : Type} [MeasurableSpace U] (m : Measure U) (G : U → ℂ)
    (a : U → B.P → ℂ) (S : Finset (B.P →₀ ℕ)) (hS : ∀ μ ∉ S, monomialMoment m G a μ = 0) (o : W.Ω i) :
    (fun g => ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2) m G a (o, g)) =
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) m G a := by
  funext g
  rw [intS_apply_eq_sum_monomialMoment _ _ _ _ S hS, intS_apply_eq_sum_monomialMoment _ _ _ _ S hS]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [(hMexp B.toPlaces (W.Pt i → ℂ)).2.2.2.2 (W.Pt i) _ μ (o, g),
    (hMexp B.toPlaces (W.K → ℂ)).2.2.2.2 W.K _ μ g]

theorem mean_intS_eq_integral_mul_mean (hMI : ArtinGalois.CoefficientwiseIntegralClaims.MeanInt) (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c)
    (o : W.Ω i) (hmean : ∀ (F : W.Pt i → ℂ) a, W.mean i F a = W.placewiseMean i (fun g => F (o, g)) a)
    {U : Type} [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ) (Θ₀ : B.P → ℂ) (w : B.P → ℝ)
    (L M l : ℝ) (hl : 1 ≤ l) (hF : ArtinGalois.CoefficientwiseIntegralClaims.Fam m G a L) (S : Finset (B.P →₀ ℕ)) (hS : ∀ μ ∉ S, monomialMoment m G a μ = 0)
    (hoff : ∀ u p, pl p ∈ W.S → a u p = 0) (ha : ∀ u p, ‖a u p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hΘ : ∀ p, ‖Θ₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (hw : Summable w) (hwb : ∀ u p, ‖a u p * Θ₀ (bar p)‖ ≤ w p)
    (Ft : W.Pt i → ℂ) (hFt : (fun g => Ft (o, g)) ∈ W.LenK i l) :
    Integrable (fun u => G u * D (a u) Θ₀ * W.mean i Ft (Θ₀ + a u)) m ∧
    W.placewiseMean i (fun g => Ft (o, g) * ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2) m G a (o, g)) Θ₀ =
      ∫ u, G u * D (a u) Θ₀ * W.mean i Ft (Θ₀ + a u) ∂m := by
  obtain ⟨h1, h2⟩ := hMI B c W hPax hA3 i U m G a Θ₀ w L M l hl hF hoff ha hΘ hw hwb _ hFt
  simp only [hmean]
  refine ⟨h1, ?_⟩
  rw [← h2]
  congr 1
  funext g
  rw [← intS_quadraticExpSeries_slice W i hMexp m G a S hS o]
  rfl

end world
end ArtinGaloisProofs.A6Flat
