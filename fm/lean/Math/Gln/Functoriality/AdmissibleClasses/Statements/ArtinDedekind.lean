import Gln.Functoriality.AdmissibleClasses.Statements.Main
open NumberField
namespace AutomorphicRepresentation
section
variable (Ad : ∀ (K : Type) [Field K], Prop)
def ArtinForCyclicA5Sections : Prop := ∀ (F : Type) [Field F] [NumberField F], Ad F → SolubleTowers.ArtinIf F fun _ ρ => HasCyclicOrA5Sections ρ.range
def DedekindForCyclicA5Sections : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M], Ad F → IsGalois F M → HasCyclicOrA5Sections Gal(M/F) →
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s
def StrongArtinForCyclicA5Sections : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Ad F →
  StrongArtin F rec fun _ ρ => HasCyclicOrA5Sections ρ.range
def ArtinDedekind : Prop := ArtinForCyclicA5Sections Ad ∧ DedekindForCyclicA5Sections Ad ∧ StrongArtinForCyclicA5Sections Ad
end
def ArtinDedekindAdmissibleBase : Prop := A5FunctorialitySolubleBelowTower ∧ ArtinDedekind fun K _ => SolubleTowers.Admissible K
def A5FunctorialityWithArtinDedekind : Prop := Final ∧ ArtinDedekind fun K _ => IsCyclicA5Admissible K
end AutomorphicRepresentation
