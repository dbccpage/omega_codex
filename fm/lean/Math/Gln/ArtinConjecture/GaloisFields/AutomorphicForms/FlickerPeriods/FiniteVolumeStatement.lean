import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.SmoothPeriodStatement
set_option autoImplicit false
open MeasureTheory NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodDomainFiniteVolume

def FinPer : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ n, 0 < n → letI : MeasurableSpace (RamanujanSelberg.G k n) := borel _; ∀ (μ : Measure (RamanujanSelberg.G k n)) D,
    IsFiniteMeasureOnCompacts μ → μ (ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n)ᶜ = 0 → (∀ h ∈ ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n, μ.map (h * ·) = μ) →
    IsFundamentalDomain (ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n) D μ → μ D < ⊤

end ArtinGalois.AutomorphicHeckeAnalysis.PeriodDomainFiniteVolume
