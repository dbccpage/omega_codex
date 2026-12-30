import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CentreAndTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

def GaugeUnderDiagonalSigns : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (A : G k m → ℂ) (s : Fin m → (Ad k)ˣ) (c₀ : ℂ), (∀ i, s i = 1 ∨ s i = -1) → IsGaugeDominated A → IsGaugeDominated fun h => c₀ * A (dg s * h)
def OperatorAsSumOfRightTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) u u' ϖ ϖ' p f f' P d, 0 < m → Two (m := m) S u u' ϖ ϖ' p f f' P d → ∃ m₀ : G k m →₀ ℂ, (∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) ∧
  ∀ F : G k m → ℂ, (∀ x ∈ KO u m, ∀ g, F (g * finitePlaceEmbedding u x) = F g) → (∀ x ∈ KO u' m, ∀ g, F (g * finitePlaceEmbedding u' x) = F g) → (∀ h, oH u u' ϖ ϖ' P F h = m₀.sum fun y c => c * F (h * y)) ∧
    (∀ x ∈ KO u m, ∀ g, oH u u' ϖ ϖ' P F (g * finitePlaceEmbedding u x) = oH u u' ϖ ϖ' P F g) ∧ ∀ x ∈ KO u' m, ∀ g, oH u u' ϖ ϖ' P F (g * finitePlaceEmbedding u' x) = oH u u' ϖ ϖ' P F g

end GeneralLinearForms.ArchimedeanConverse
