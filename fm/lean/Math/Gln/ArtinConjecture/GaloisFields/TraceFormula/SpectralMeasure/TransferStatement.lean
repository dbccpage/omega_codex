import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TwistNormalisation
set_option autoImplicit false
open NumberField MeasureTheory Complex
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.PW DworkFamily.St
def configurationDatum {k : Fld} [NumberField k] [IsCMField k] {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → ArtinGalois.PW.Form k)
    (t : Fin m → ℝ) : ArtinGalois.Pair.Dat k := fun v j =>
  if v ∈ Sg then 0 else if j = 0 then ((∑ a, (π a).out.1.n : ℕ) : ℂ) else
    ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j
def IsUnramifiedConfiguration {k : Fld} [NumberField k] [IsCMField k] {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → ArtinGalois.PW.Form k) : Prop :=
  ∀ v ∉ Sg, ∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ
def ConfigurationStrongMultiplicityOne : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → ∀ (k : Fld) [NumberField k] [IsCMField k]
  (Sg : Finset (RamanujanSelberg.Pl k)) (m m' : ℕ) (π : Fin m → ArtinGalois.PW.Form k) (π' : Fin m' → ArtinGalois.PW.Form k) (t : Fin m → ℝ) (t' : Fin m' → ℝ),
  IsUnramifiedConfiguration Sg π → IsUnramifiedConfiguration Sg π' → configurationDatum Sg π t = configurationDatum Sg π' t' → ∃ e : Fin m ≃ Fin m', π' ∘ e = π ∧ t' ∘ e = t
def SumDatumIsConfigurationDatum : Prop := ArtinGalois.PW.TwNorm → Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → ∀ (k : Fld) [NumberField k] [IsCMField k]
  (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg r S x →
  ∃ (m : ℕ) (π : Fin m → ArtinGalois.PW.Form k) (t : Fin m → ℝ), ∑ a, (π a).out.1.n = r ∧ IsUnramifiedConfiguration Sg π ∧ x = configurationDatum Sg π t
def CountableNormalisedCuspForms : Prop := Tree → ∀ (k : Fld) [NumberField k] [IsCMField k], Countable (ArtinGalois.PW.Form k)
def BorelSectionOrbits : Prop := ∀ (m : ℕ) {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (G : Subgroup (Equiv.Perm (Fin m))) (D : (Fin m → ℝ) → Y), Continuous D →
  (∀ t t', D t = D t' ↔ ∃ e ∈ G, t' = t ∘ e) →
  ∃ s : Y → (Fin m → ℝ), Measurable s ∧ MeasurableSet (Set.range D) ∧ ∀ y ∈ Set.range D, D (s y) = y
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
