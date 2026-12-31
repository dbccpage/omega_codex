import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Unitarity
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.AnalyticBound
set_option autoImplicit false

theorem ArtinGalois.DualConjugateEpsilonShape.oftenGoodEpsilonShapeAssembly_holds : ArtinGalois.DualConjugateEpsilonShape.OftenGoodEpsilonShapeAssembly := by
  unfold ArtinGalois.DualConjugateEpsilonShape.OftenGoodEpsilonShapeAssembly
  intro hEnt hBnd hFE
  unfold ArtinGalois.DualConjugateEpsilonShape.OftenGoodOfEpsilonShape
  intro tree main gw ms ct e2 a12 temp rs rsfe dc es em
  exact ArtinGaloisProofs.a13.reduce3 (fun a b c d e f g => hEnt temp a b c d e f g)
    (fun a b c d e f g => hBnd a b c d e f g temp rs em)
    (fun a b c d e f g => hFE a b c d e f g temp rsfe dc es em) tree main gw ms ct e2 a12
