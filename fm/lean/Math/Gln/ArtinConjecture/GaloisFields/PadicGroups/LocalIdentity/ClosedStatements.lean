import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitSlices
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
def SplitWhittakerProductAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitWhittakerProductOfUnique (F := F) (k := k)
def SplitFixedPlaceWhittakerAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitFixedPlaceWhittakerOfProduct (F := F) (k := k)
def InertUnramifiedWhittakerAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertUnramifiedWhittakerClaim (F := F) (k := k)
def SplitUnramifiedWhittakerAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitUnramifiedWhittakerClaim (F := F) (k := k)
def L5c : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], L5 (F := F) (k := k)
def SplitFlickerGammaAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], L5S (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
