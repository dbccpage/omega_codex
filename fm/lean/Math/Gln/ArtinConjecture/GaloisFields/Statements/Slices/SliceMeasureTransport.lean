import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.PointwiseMajorant
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EquivariantMapDerivatives
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def SliceSpectralMeasureExists : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → SMa' →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r) (ι : Type)
  (Sg : ι → Finset (RamanujanSelberg.Pl k)) (w : ι → RamanujanSelberg.G k r → ℂ) (ν : ι → Measure (Dat k)) (d : ι → Dat k → ℂ),
  0 < r → (∀ t, Z.IsWhittakerSpectralMeasure (Sg t) (w t) (ν t) (d t)) → ∑' t, ν t Set.univ < ⊤ →
  ∃ Λ : ConfigurationMeasure k, ∀ (m : ℕ) (π : Fin m → Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F →
    (∃ B, ∀ t, ‖F t‖ ≤ B) → HasSum (fun t => ∫ x, lift (Sg t) π F x * d t x ∂ν t) (∫ t, F t * Λ.d π t ∂Λ.ν π)

def LiftB : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → SMa' →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ), ∃ C : ℝ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ)
  (π : Fin m → Form k) (S : RamanujanSelberg.RealIsobaricSum k) (x : Dat k), m ≤ r → IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) →
    ‖lift Sg π F x‖ ≤ C

def LiftIntegralIndepOfPlaces : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → SMa' →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 0 < r → ∃ j : ℕ,
  ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (Dat k)) (d d' : Dat k → ℂ),
    Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B → Z.Sob j B w →
    Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Measurable F →
      (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν'
def XSg : Prop := ArtinGalois.PW.TwNorm → LiftIntegralIndepOfPlaces ∧ LiftB
def XOm : Prop := ArtinGalois.PW.TwNorm → LiftB → SliceSpectralMeasureExists
def TruncationOfSliceTransport : Prop := SliceSpectralMeasureExists → LiftB → LiftIntegralIndepOfPlaces → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumTruncationOfInputs
def AgreementOfSliceTransport : Prop := LiftIntegralIndepOfPlaces → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumAgreementOfInputs
def MixSizeClaim : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardDatumMixSizeOfConjugation
def LocalVariationOfLiftIntegral : Prop := LiftIntegralIndepOfPlaces → LiftB → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → IsobaricDataBorel → ArtinGalois.PW.TwNorm → ArtinGalois.AutomorphicHeckeAnalysis.L8.LocalVariationOfPureSystems
end ArtinGalois.AutomorphicHeckeAnalysis.SliceMeasureTransport
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sv
open ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St
def SliceThetaMajorantUniformBound : Prop := Unimod → ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 1 ≤ r → ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ,
  ∀ R : ℕ, 0 < R → ∫⁻ u in Z.DU, SliceThetaMajorant Z K R u.1 ∂Z.μU ≤ ENNReal.ofReal (C * (R : ℝ) ^ O)
def J2 : Prop := J ∧ SliceThetaMajorantUniformBound ∧ SliceThetaMajorantBound
def SliceSumOfUniformMajorant : Prop := SliceThetaMajorantUniformBound → ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → SliceSumOfSupportDecay
def SliceDerivativeOfMajorant : Prop := SliceThetaMajorantUniformBound → SliceThetaMajorantBound → ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → SliceDerivativeOfSupportDecay
def SliceDecayOfArchimedeanRegularity : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → SliceDecayBoundOfUnimodular
end ArtinGalois.AutomorphicHeckeAnalysis.Sv
namespace ArtinGalois.AutomorphicHeckeAnalysis.Hd
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def EquivariantMapCommutesSmoothDeriv : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (ι : Type)
  (Ψ : ι → (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k r → ℂ)),
  (∀ φ ∈ V, IsSmoothAutomorphicModerateGrowth φ ∧ (∀ g : RamanujanSelberg.G k r, (fun a => φ (a * g)) ∈ V) ∧ (∀ l, der l φ ∈ V) ∧
    ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V) →
  V ≤ Submodule.span ℂ {ψ | ∃ φ ∈ V, IsHeckeEigenfunctionAt Sg x φ ∧ ∃ g : RamanujanSelberg.G k r, ψ = fun a => φ (a * g)} →
  (∀ φ ∈ V, ∀ i, Continuous (Ψ i φ)) →
  (∀ φ ∈ V, ∀ i (g : RamanujanSelberg.G k r), Ψ i (fun a => φ (a * g)) = fun a => Ψ i φ (a * g)) →
  (∀ φ ∈ V, ∀ i β, IsAdelicTestFunction₂ Sg β → Z.R β φ ∈ V → Ψ i (Z.R β φ) = Z.R β (Ψ i φ)) →
  ∀ φ ∈ V, ∀ i, IsSmoothAtInfinity₃ (Ψ i φ) ∧ ∀ l, Ψ i (der l φ) = der l (Ψ i φ)

def Frame : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ) (F : RamanujanSelberg.G k r → ℂ), IsSmoothAtInfinity₃ F →
  ∀ (g : RamanujanSelberg.G k r) (w : InfinitePlace k), AutomorphicRepresentationsGL.SmoothG fun h : GL (Fin r) ℂ => F (g * complexPlaceInclusion₂ w h)
def SmoothEquivariantDerivOfUnimodular : Prop := Unimod → EquivariantMapCommutesSmoothDeriv ∧ EquivariantMapCommutesDerivatives
def XFrame : Prop := Frame
end ArtinGalois.AutomorphicHeckeAnalysis.Hd
