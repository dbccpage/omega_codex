import Gln.ArtinConjecture.AllFields.EveryField.Companions.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.LaurentCancellation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA ArtinAllFields.EF ArtinAllFields.EF.Companions₂

theorem isOver_of_smul {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : Torus K}
    {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [IsDomain Λ] {a : Λ} (ne : a ≠ 0) {x : 𝒯.E.𝔸 Λ}
    (h : (a • x).IsOver) : x.IsOver :=
  isOver_of_smul_of_top 𝒯.E 𝒯.top ne h

end ArtinAllFieldsProofs.OverconvergentValueMap
