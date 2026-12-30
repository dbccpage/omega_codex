import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.FrobeniusLiftStatement
open PadicSections.G.SectionDatumSenTheory

def UnitHasCoprimePowerCongruentOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (c : ℂ_[l]), ‖c‖ = 1 → ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ ‖c ^ m - 1‖ < 1

def FrobeniusLiftOnRootsOfUnity : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), ∃ (σ : Au l) (f : ℕ), 0 < f ∧ IsIsometryFixingField k σ ∧
  ∀ (ζ : ℂ_[l]) (n : ℕ), 0 < n → ¬ l ∣ n → ζ ^ n = 1 → σ ζ = ζ ^ l ^ f

end PadicSections.G.ArtinSchreierPicard.FrobeniusLiftStatement
