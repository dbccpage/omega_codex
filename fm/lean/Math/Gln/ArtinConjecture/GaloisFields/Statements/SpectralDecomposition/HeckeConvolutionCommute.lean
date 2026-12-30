import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.SpectralMeasureComparison
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def HkR : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (α w : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k)
  (y : GL (Fin r) (p.adicCompletion k)), IsAdelicTestFunction₂ Sg α → Z.L2 Sg w → p ∉ Sg →
  Z.R α (RamanujanSelberg.hecke p y w) = RamanujanSelberg.hecke p y (Z.R α w)
def XAnn : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k))
  (S : RamanujanSelberg.RealIsobaricSum k) (x : Dat k), IsDatumOfIsobaricSum Sg r S x → ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
    (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m
def XConj : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k))
  (S : RamanujanSelberg.RealIsobaricSum k) (x : Dat k), IsDatumOfIsobaricSum Sg r S x → ∀ v ∉ Sg, ∀ g : GL (Fin r) (v.adicCompletion k),
    star (evX x v g) = evX x v g⁻¹
def SpectralMeasuresComparison : Prop := SpectralMeasureNoShiftsEmbedded → BilinearSpectralMeasure → Unimod → HkR → XAnn → XConj → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k))
  (u α κ : RamanujanSelberg.G k r → ℂ) (ν : Measure (Dat k)) (d : Dat k → ℂ) (ν' : Measure (Dat k)) (d' : Dat k → ℂ),
  Z.Unr Sg → Z.InPoincareClosure Sg u → IsAdelicTestFunction₂ Sg α → Z.L2 Sg κ →
  (∀ w, Z.L2 Sg w → Z.WhittakerCoefficientAt (Z.R α w) 1 = ∫ g in Z.D, w g * star (κ g) ∂Z.μ) →
  Z.IsMixedSpectralMeasure Sg u κ ν d → Z.IsWhittakerSpectralMeasure Sg (Z.R α u) ν' d' → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = ∫ x, G x * d' x ∂ν'
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises
