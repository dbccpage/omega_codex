import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.HeckeOperators
set_option autoImplicit false
namespace ArtinGalois.Fam
def SpecFreeTC : Prop := OpsIn2 → LevDownM2 → (∀ B : Base, DescendedLatticeFreeSpanning (B := B)) → SpecFreeT
end ArtinGalois.Fam
