import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LinearWeights.CosetReindexing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePointWeights.CosetRepresentatives

set_option autoImplicit false

theorem ArtinGalois.BNodes15.i8LinEx_holds : ArtinGalois.BNodes15.I8LinEx :=
  ArtinGaloisProofs.VertexWeightTable.i8LinEx_of
    (fun p _ d1 d2 d3 d4 d5 d6 d7 =>
      ⟨ArtinGaloisProofs.VertexLabelsAndWeights.cm_holds p d1 d2 d3 d4 d5 d6 d7, ArtinGaloisProofs.VertexLabelsAndWeights.unr_holds p d1 d2 d3 d4 d5 d6 d7⟩)
    (ArtinGaloisProofs.VertexWeightTable.pieceC_of ArtinGaloisProofs.VertexLabelsAndWeights.cos_holds)
