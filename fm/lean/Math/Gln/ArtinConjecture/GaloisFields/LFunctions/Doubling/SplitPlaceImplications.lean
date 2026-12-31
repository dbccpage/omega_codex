import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ

def DblConvJ : Prop := ∀ (x : LF) (n : ℕ), @CoefBd x n → @ConvBd x n → @DblConv x n

def LocalDoublingFactorizationOfBounds : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingUnfolding x n → @CoefBd x n → @ConvBd x n → GodementJacquetLocal → @LocalDoublingFactorization x n

end ArtinGalois.TDbl
