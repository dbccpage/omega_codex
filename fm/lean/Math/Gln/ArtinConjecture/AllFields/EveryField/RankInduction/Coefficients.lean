import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
namespace ArtinAllFields.EF
open ArtinSoluble IsLocalRing

class IsScal (p : outParam ℕ) (O : Type) [CommRing O] : Prop extends CA.IsCNL O where
  [isDomain : IsDomain O]
  [isDVR : IsDiscreteValuationRing O]
  [charZero : CharZero O]
  [isAlgClosed : IsAlgClosed (ResidueField O)]
  p_mem : (p : O) ∈ maximalIdeal O

attribute [instance 50] IsScal.isDomain IsScal.isDVR IsScal.charZero IsScal.isAlgClosed
variable {p : ℕ} {O : Type} [CommRing O] [h : IsScal p O]
instance (priority := high) IsScal.isLocalRing' : IsLocalRing O := h.isLocalRing
instance (priority := high) IsScal.pComplete : PComplete p O := .of_mem (maximalIdeal O) h.p_mem

end ArtinAllFields.EF
