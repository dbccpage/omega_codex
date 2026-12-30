import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FromCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.Main

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayerCanonicalGenerator

open B LabelledGroupData UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem inducedPreservesCanonicalGensGeneral_top'
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesCanonicalGensGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  canonicalGenerators_of_place_correspondence S nu ze Sf iota pl As hL0 (limitLayerPlaceCorrespondence_of' S nu ze Sf iota pl As hL0)

end LimitLayerCanonicalGenerator
end G
end PadicSections
