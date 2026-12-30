import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.BlockCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂

theorem blockGoal_of_tan (hTan : BlockTanGoal) : ArtinAllFieldsProofs.LocalBlockLemma.BlockGoal := blockGoal_of blockCountGoal hTan

theorem blockTriangularSmooth_of_tangentBound {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}
    (h : b + 2 * D.b ≤ n) (hTan : BlockTanGoal) : ArtinAllFieldsProofs.LocalBlockTriangular.BlockTriangularSmooth O D n b :=
  blockTriangularSmooth_of_blockGoal h (blockGoal_of_tan hTan)

end ArtinAllFieldsProofs.BlockCountTangentBound
