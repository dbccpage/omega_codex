import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.GaloisQuotientFields
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.ExistenceOfFullLevel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Assembly
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem eventually_full (A : D.Cls) (n : ℕ) : ∀ᶠ S in far A, Full n D S.set := by
  obtain ⟨M₁, M₂, hQ⟩ := ArtinAllFieldsProofs.EventuallyFullOrder.exists_kTwo D n
  obtain ⟨S₀, hS₀⟩ := ArtinAllFieldsProofs.EventuallyFullOrder.exists_full_level hQ.isOpen A
  refine Filter.eventually_map.2 (Filter.eventually_atTop.2 ⟨S₀, fun S hS => ?_⟩)
  exact ArtinAllFieldsProofs.EventuallyFullOrder.full_of_fills hQ S.1.isLevel S.2.stable
    (fun w h => (S.2.mem w h).imp id fun h => ⟨A.moving w h, A.split w h⟩) (hS₀ S hS)

end ArtinAllFields.EF.EveryFieldAutomorphy
