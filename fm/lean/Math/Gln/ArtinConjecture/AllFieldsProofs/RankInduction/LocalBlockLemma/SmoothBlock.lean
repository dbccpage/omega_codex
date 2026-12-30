import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockTangentBound.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

theorem smooth_block_of_A_tan (hA : ArtinAllFieldsProofs.LocalBlockTriangular.BlockDiagonalSmoothOverBlocks O D n b) (hTan : BlockTanGoal) {S : D.K.Lev}
    {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (N : Nice ((blk D b).all O n S) 𝔭 𝔶)
    (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (w : Whole b 𝔭) {Z : Set ℕ} (hZ : tIdeal O D n Z ≤ 𝔭) :
    SmoothAt (blockMap O D n b) (blks O D) (blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z) 𝔭 :=
  ArtinAllFieldsProofs.LocalBlockTriangular.smooth_block_of (ArtinAllFieldsProofs.LocalBlockTriangular.localBlock_of h hA (blockTriangularSmooth_of_tangentBound h hTan)) U h N h0 w hZ

theorem smooth_block_of_A (hA : ArtinAllFieldsProofs.LocalBlockTriangular.BlockDiagonalSmoothOverBlocks O D n b) {S : D.K.Lev}
    {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (N : Nice ((blk D b).all O n S) 𝔭 𝔶)
    (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (w : Whole b 𝔭) {Z : Set ℕ} (hZ : tIdeal O D n Z ≤ 𝔭) :
    SmoothAt (blockMap O D n b) (blks O D) (blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z) 𝔭 :=
  smooth_block_of_A_tan hA ArtinAllFieldsProofs.BlockTangentBound.blockTanGoal U h N h0 w hZ

end ArtinAllFieldsProofs.BlockCountTangentBound
