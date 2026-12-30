import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part01
noncomputable section
namespace PadicSections.G.ProLSectionsOverRationals
open PadicSections.G.SectionDatumSenTheory
def Z2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l), (∀ f : PruferNode l 1 → ℂ_[l], IsIwasawaFunction₂ E f → {x | f x = 0}.Infinite → f = 0) ∧
  (∀ f : PruferNode l 2 → ℂ_[l], IsIwasawaFunction₂ E f → ProLSectionsOverRationals.HoldsInfinitelyOftenAtLevels (fun x => f x = 0) → f = 0) ∧
  (∀ f : PruferNode l 1 → ℂ_[l], HasGrowthOrder E 0 f → {x | f x ≠ 0}.Finite → f = 0) ∧ ∀ p q : PruferNode l 1 → ℂ_[l], HasGrowthOrder E 0 p → HasGrowthOrder E 0 q → q ≠ 0 →
    (∀ σ, Iso σ → ∀ x, σ (p x) * q x = p x * σ (q x)) → ∃ c : ℚ_[l], ∀ x, p x = algebraMap _ _ c * q x
end PadicSections.G.ProLSectionsOverRationals
