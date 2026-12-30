import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Dense
namespace ArtinSoluble.C.Zeta.Flip
open PadicHodge Rec
variable {p : ℕ} [Fact p.Prime]

theorem Leg.dense (L : Leg p) : Dense {α | ∃ Ψ, IsSchwartz Ψ ∧ Ψ 0 = 0 ∧
    α = L.G.frac (Rec.emb L.K ∘ L.s) L.v Ψ ((Set.range (Rec.emb L.K ∘ L.s)).indicator 1)} := L.base.dense

end ArtinSoluble.C.Zeta.Flip
