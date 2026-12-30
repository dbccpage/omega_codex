import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseIdentity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitInductiveStep.ColumnPointwiseStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepPositive
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem pointwiseStep_of_unfoldedPointwiseStep (hP : ArtinGalois.EllipticWhittakerLocal.PtBSt2 (F := F) (k := k)) : ColumnPointwiseStepIdentity (F := F) (k := k) := by
  intro G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  exact hP G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl

end ArtinGaloisProofs.InertOrbitStepPositive

theorem ArtinGalois.EllipticWhittakerLocal.inertStepPosOfPointwiseIdentity_holds : ArtinGalois.EllipticWhittakerLocal.InertStepPosOfPointwiseIdentity := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertStepPosOfPointwiseIdentity
  intro F k _ _ _ _ _ hP hI _
  exact ArtinGaloisProofs.InertOrbitStepPositive.reduce
    (ArtinGaloisProofs.InertOrbitStepPositive.pointwiseStep_of_mergedPointwiseStepIdentity (ArtinGaloisProofs.InertOrbitStepPositive.mergedPointwiseStep_of_columnPointwiseStep (ArtinGaloisProofs.InertOrbitStepPositive.pointwiseStep_of_unfoldedPointwiseStep hP))) hI
