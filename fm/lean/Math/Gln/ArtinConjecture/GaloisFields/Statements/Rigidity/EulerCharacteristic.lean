import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PoitouTateDuality

set_option autoImplicit false

namespace ArtinGalois.BNodes30

def PoitouTateAdjointForm : Prop := ArtinGaloisProofs.SelmerVanishingRigidity.PoitouTateAdjoint
def CrystallineDimensionFormula : Prop := ArtinGaloisProofs.SelmerVanishingRigidity.CrystallineLocalDimensionSum
def Euler : Prop := ArtinGaloisProofs.SelmerVanishingRigidity.TateGlobalEulerCharacteristic
def Claims8 : Prop := ArtinGaloisProofs.SelmerVanishingRigidity.Claims8
def SelmerGroupVanishes : Prop := ArtinGaloisProofs.SelmerVanishingRigidity.SelmerVanishingOfDuality
def RigidityOfSelmerVanishing : Prop := ArtinGaloisProofs.SelmerVanishingRigidity.RigidityOfSelmerVanishingClaims
def RigidityOfPoitouTateEuler : Prop := PoitouTateAdjointForm → CrystallineDimensionFormula → Euler → Claims8 → SelmerGroupVanishes → RigidityOfSelmerVanishing → ArtinGalois.BNodes3.RigidityUnderCondition

end ArtinGalois.BNodes30
