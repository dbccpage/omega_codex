import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopFieldSteps
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TopFieldAssembly
open ArtinGalois.TopFieldSteps
def TopFieldT3 : Prop := UniformLocalGaloisExtension → Fields → SuppK1 → WeakBaseChangeSatakeData → IsobaricSumLocalParameter → ArtinGalois.TopFieldLocalInputs.TopFieldT
end ArtinGalois.TopFieldAssembly
