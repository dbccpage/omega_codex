import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.Unobstructed
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.LocalH2TrivialCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function
open scoped Classical Matrix

theorem local_two_cocycle_eq_coboundary {p : ℕ} [Fact p.Prime] {D : Setting p} {w : Place p} (hw : w ∈ pPlaces p) (B κ : Type) [CommRing B] [IsCNL B] [IsDomain B]
    [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ] (hpB : (p : B) ∈ maximalIdeal B)
    (c : LocalPair.LG D.K.K w → LocalPair.LG D.K.K w → κ) (cc : IsCont B fun g : LocalPair.LG D.K.K w × LocalPair.LG D.K.K w => c g.1 g.2)
    (rel : ∀ a b d, c (a * b) d + c a b = c b d + c a (b * d)) :
    ∃ u : LocalPair.LG D.K.K w → κ, IsCont B u ∧ ∀ a b, c a b = u b - u (a * b) + u a :=
  LocH2Aux.main hw B κ hpB c cc rel

end ArtinAllFieldsProofs.LiftingAtP
