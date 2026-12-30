import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.LFunctions.TensorConductor.UniformBound
set_option autoImplicit false

theorem ArtinGalois.ComparisonReductions.tensorConductorReduction_holds : ArtinGalois.ComparisonReductions.TensorConductorReduction := by
  unfold ArtinGalois.ComparisonReductions.TensorConductorReduction ArtinGalois.LocalConstantReductions.TensorConductorReduction
  intro _ _ _ hCond
  unfold ArtinGalois.LocalGlobalCompatibilityInputs.TensorConductorBound ArtinGalois.Par.AllL
  intro a ε r hL x D n m c V
  exact ArtinGaloisProofs.TensorProductConductor.core hL.1 (hCond.2.2 a ε r hL).1 hCond.2.1 x D n m c V
