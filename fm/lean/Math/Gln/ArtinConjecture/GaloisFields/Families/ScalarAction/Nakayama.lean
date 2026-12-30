import Gln.ArtinConjecture.GaloisFields.Families.ScalarAction.SpanningLift
import Gln.ArtinConjecture.GaloisFields.Families.ScalarAction.ResidualSpanning
set_option autoImplicit false
open Matrix

theorem ArtinGalois.Fam.heckeChainMapsSpanEnd_holds : ArtinGalois.Fam.HeckeChainMapsSpanEnd := by
  unfold ArtinGalois.Fam.HeckeChainMapsSpanEnd
  intro B D c H C _ R _ σ r K _ ρ y e Ep rD dD f g hE hD hS
  exact ArtinGaloisProofs.SpanningMatrixLift.span_lift ρ (fun h : H => g D.β * C.hR σ r h D.β * f D.β)
    (ArtinGaloisProofs.SpanningMatrixLift.span_K C σ r ρ y e Ep rD dD f g D.β hE hD hS)
