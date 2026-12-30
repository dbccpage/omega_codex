import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FiniteFreeResolution
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ArithmeticFiniteness.CocycleDetection
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ArithmeticFiniteResolution
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

theorem arithResJ_holds : ArtinGalois.ArithmeticFiniteResolution.ArithResJ := by
  unfold ArtinGalois.ArithmeticFiniteResolution.ArithResJ ArtinGalois.ArithmeticCohomologyFiniteness.ArithFin
  intro hR K _ _ N X E _ _ e Φ 𝒱 k eq _hM hS a
  exact ArtinGaloisProofs.FiniteClassDetection.detect ((ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k).comp (ArtinGalois.ArithmeticCohomologyFiniteness.Gam X.U a).subtype) X.q (hR K N X hS a X.q)

end ArtinGalois.ArithmeticFiniteResolution
