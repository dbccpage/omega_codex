import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
open NumberField
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

def above {k : Fld} [NumberField k] [IsCMField k] (Sg : Finset (places k).V) : Finset (RamanujanSelberg.Pl k) := Sg.biUnion fun v => {v.1, conjOf v.1}

theorem notMem_above {k : Fld} [NumberField k] [IsCMField k] {Sg : Finset (places k).V} {w} :
    w ∉ above Sg ↔ ∀ v ∈ Sg, w ≠ v.1 ∧ w ≠ conjOf v.1 := by
  simp only [above, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and, not_or]

def PeterssonProductFormula : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n _ => ∃ E : Finset (places k).V,
  ∀ Sg : Finset (places k).V, E ⊆ Sg → ∃ c : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) →
    (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ) → ℂ,
  ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → (W0 T Tw n gc).S ⊆ Sg → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf',
    Match T gc Tw n i τ π → Iso τ φ → Iso τ φ' → WhittakerFactorsOverPlaces g φ Wi Wf → WhittakerFactorsOverPlaces g φ' Wi' Wf' → SphOff Sg Wf → SphOff Sg Wf' →
    peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) Sg π : ℂ) * ∏ v ∈ Sg, localKirillovProduct g v Wf Wf'

end ArtinSoluble.X.A12.Norm
