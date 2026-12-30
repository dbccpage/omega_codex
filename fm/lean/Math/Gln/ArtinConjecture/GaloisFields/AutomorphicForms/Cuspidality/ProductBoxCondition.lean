import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.CuspConditionProductMeasure
variable {K : Type} [Field K] [NumberField K] {n i : ℕ}

theorem cusp_any {φ : RamanujanSelberg.G K n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (h0 : 0 < i) (hn : i < n)
    (m : MeasurableSpace (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad K)) (hm : m = borel _)
    (μ : @Measure (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad K) m) (hμ : μ.IsAddHaarMeasure) (g : RamanujanSelberg.G K n) :
    ∫ x in RamanujanSelberg.UnipotentRadicalParametrization.ProductFundamentalDomain K n i, φ (RamanujanSelberg.uni x * g) ∂μ = 0 := by
  subst hm
  have := hμ
  exact hφ.cusp i h0 hn μ _ (RamanujanSelberg.UnipotentRadicalParametrization.fdP μ) g

end ArtinGaloisProofs.CuspConditionProductMeasure

theorem ArtinGalois.GlobalWhittakerIntegral.cuspI_holds : ArtinGalois.GlobalWhittakerIntegral.CuspConditionAsIntegral := by
  unfold ArtinGalois.GlobalWhittakerIntegral.CuspConditionAsIntegral
  intro K _ _ n φ hφ i h0 hn g
  exact ArtinGaloisProofs.CuspConditionProductMeasure.cusp_any hφ h0 hn MeasurableSpace.pi
    (Pi.borelSpace (X := fun _ : RamanujanSelberg.Blk n i => RamanujanSelberg.Ad K)).measurable_eq _ inferInstance g
