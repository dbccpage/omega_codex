import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheoremFamilies
set_option autoImplicit false
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.FiniteOrderPointsDense
def ReachK : Prop := ∀ [CanP], ArtinGalois.ZW.ReachK
def FiniteOrderDenseAll : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderDenseAll
def FiniteOrderCountableAll : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderCountableAll
end ArtinGalois.FiniteOrderPointsDense
