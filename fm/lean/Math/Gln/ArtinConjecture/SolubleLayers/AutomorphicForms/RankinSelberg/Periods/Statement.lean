import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Defs
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinSoluble.X.A12.Norm (above)
variable {k : Fld} [NumberField k] [IsCMField k]

def below (Sg : Finset (places k).V) : Finset (RamanujanSelberg.Pl (maximalRealSubfield k)) := Sg.image fun v => v.1.under (𝓞 (maximalRealSubfield k))

def FlickerPeriodFormula : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n _ => ∃ E : Finset (places k).V, ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∀ Sg : Finset (places k).V, E ⊆ Sg → ∃ c : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) → ℂ,
  ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → (W0 T Tw n gc).S ⊆ Sg → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf,
    Match T gc Tw n i τ π → Iso τ φ → WhittakerFactorsOverPlaces g φ Wi Wf → SphOff Sg Wf → (∀ w, IsOpen {x | ∀ y, Wf w (y * x) = Wf w y}) →
    globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) Sg 1 π 0 * ∏ v ∈ Sg, locPer g v Wf

end ArtinSoluble.X.A12.Per
