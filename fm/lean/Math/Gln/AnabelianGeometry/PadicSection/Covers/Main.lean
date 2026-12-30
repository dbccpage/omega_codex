import Gln.AnabelianGeometry.PadicSection.Covers.HeisenbergCover
import Gln.AnabelianGeometry.PadicSection.Covers.Cartier
import Gln.AnabelianGeometry.PadicSection.Covers.DeuringShafarevich
import Gln.AnabelianGeometry.PadicSection.Covers.Embedding
import Gln.AnabelianGeometry.PadicSection.Covers.Frobenius.Main
import Gln.AnabelianGeometry.PadicSection.Covers.GenericFibre
import Gln.AnabelianGeometry.PadicSection.Covers.Heisenberg
import Gln.AnabelianGeometry.PadicSection.Covers.Inertia
import Gln.AnabelianGeometry.PadicSection.Covers.Lifting.Main
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Main
import Gln.AnabelianGeometry.PadicSection.Covers.RankBound
import Gln.AnabelianGeometry.PadicSection.Covers.Raynaud
import Gln.AnabelianGeometry.PadicSection.Covers.SpecialFibre

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Forms

theorem specialFibreStep : SpecialFibreStep := specialFibreStep_of genericFibreStep

theorem goodAtStep : GoodAtStep := goodAtStep_of genericFibreStep coordinateStep canonicalStep

theorem smoothCoverStep : SmoothCoverStep := smoothCoverStep_of genericFibreStep hurwitzStep

theorem deckActionStep : DeckActionStep :=
  deckActionStep_of genericFibreStep hurwitzStep specialFibreStep coordinateStep

theorem liftStep : LiftStep := liftStep_of coordinateStep genericFibreStep specialFibreStep

theorem raynaudStep : RaynaudStep :=
  raynaudStep_of coordinateStep canonicalStep genericFibreStep specialFibreStep smoothCoverStep

theorem rankBoundStep : RankBoundStep :=
  rankBoundStep_of goodAtStep deckActionStep (hasseWittStep_of coordinateStep canonicalStep)

theorem exists_heisenbergCover {p : ℕ} [Fact p.Prime] {X : Curve p} {z : ValuationSubring X.Ω}
    (hp : 5 ≤ p) (hX : HasGoodReduction p X.k X.F) (hz : IsPlace X.k z) :
    ∃ (Y : X.Cover) (v : ValuationSubring X.Ω) (g : ℕ) (Γ : Subgroup X.Galois) (γ c : Γ)
      (_ : Algebra (PadicAlgCl p) X.Ω) (Φ : Frame X v),
      X.IsRational Y z ∧ Φ.IsSmooth Y ∧ Φ.x ∈ Y ∧ IsHeisenbergCover X Y v g Γ γ c := by
  obtain ⟨v, hv⟩ := smoothModelStep p X (by omega) hX
  obtain ⟨Y, h⟩ := exists_heisenbergCover_of goodAtStep hurwitzStep smoothCoverStep
    (largeRankStep_of goodAtStep hurwitzStep deckActionStep liftStep raynaudStep
      (ordinaryRankStep_of coordinateStep canonicalStep))
    raynaudStep
    (embeddingStep_of coordinateStep (artinSchreierStep_of coordinateStep) goodAtStep deckActionStep
      liftStep)
    (finitenessStep_of goodAtStep rankBoundStep)
    (inertiaStep_of genericFibreStep specialFibreStep goodAtStep smoothCoverStep deckActionStep)
    (newOrdinaryDeuringShafarevich_of genericFibreStep hurwitzStep specialFibreStep coordinateStep
      canonicalStep)
    heisenbergQuotientStep hp hv hz
  exact ⟨Y, v, h⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers
