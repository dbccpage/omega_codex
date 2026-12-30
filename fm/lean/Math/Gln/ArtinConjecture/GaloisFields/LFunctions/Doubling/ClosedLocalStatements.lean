import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SphericalBoundStatements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence
def LocalDoublingUnfoldingAll : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingUnfolding x n
def LocalZetaValueOnSAll : Prop := ∀ (x : LF) (n : ℕ), @ZvS x n
def ConvBd2All : Prop := ∀ (x : LF) (n : ℕ), @ConvBd2 x n
def CoefBd2All : Prop := ∀ (x : LF) (n : ℕ), @CoefBd2 x n
def UnramifiedZetaValueAll : Prop := ∀ (x : LF) (n : ℕ), @UnramifiedSplitZetaIntegral x n
def DblConv2All : Prop := ∀ (x : LF) (n : ℕ), @DblConv2 x n
def LocalDoublingFactorizationContAll : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingFactorizationCont x n
end ArtinGalois.TDbl
