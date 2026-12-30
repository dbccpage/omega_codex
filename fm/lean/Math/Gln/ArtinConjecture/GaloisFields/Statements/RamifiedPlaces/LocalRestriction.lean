import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopFieldSteps
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalProperties
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.UnramifiedRestrictionExistence
open ArtinGalois.DeepPlaceCyclicExtension

def UnrOne : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ), 0 < n → ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y), NormalExt j ∧ ∀ (y' : LocalCorrespondence.LF) (j' : LocalCorrespondence.Ext x y') (ϖ : x.Kˣ), j'.deg = n → RamanujanSelberg.Unif x.v ϖ → (∃ ϖ' : y'.Kˣ, (ϖ' : y'.K) = j'.f ϖ ∧ RamanujanSelberg.Unif y'.v ϖ') → ∀ w' w, j.Im w' w → ∃ w'', j'.Im w'' w
def ResEx : Prop := ∀ (x y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (n : ℕ) (V : LocalCorrespondence.WD x n), V.N = 0 → ∃ U : LocalCorrespondence.WD y n, LocalCorrespondence.WD.IsRes j V U

def LocalRestrictionOfBoundedConductor : Prop := ArtinGalois.DeepLocalFacts.LocBddS → ArtinGalois.DeepLocalFacts.MemberConductorBound → UnrOne → ResEx → ArtinGalois.TopFieldSteps.UniformLocalGaloisExtension
end ArtinGalois.UnramifiedRestrictionExistence
