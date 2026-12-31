import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Reduction
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

def IsometryFrobeniusPowerOnRootsOfUnity : Prop := ∀ (l : ℕ) [Fact l.Prime] (σ : Au l), Iso σ → ∀ (N : ℕ) (ζ : ℂ_[l]), 0 < N → ¬ l ∣ N → ζ ^ N = 1 →
  ∃ b : ℕ, σ ζ = ζ ^ l ^ b

end PadicSections.G.LocalCurveModels
