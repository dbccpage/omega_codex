import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.NormCharacterForm
namespace ArtinSoluble.X.A12
open ArtinGalois.Pair ArtinGaloisProofs.i1
theorem CFormOps_holds : ArtinGalois.BaseChangeLemmaOfInputs.CFormOps := fun F _ _ f hf => by
  obtain ⟨a, b, -⟩ := ArtinGalois.InducedDatumApproximation.tw_holds F
  refine ⟨b f hf, fun t => (a f (chF t) hf (normCharacterForm_spherical t) rfl).imp fun g h => ⟨h.1, h.2.1, Filter.Eventually.mono h.2.2 fun v h m hm => ?_⟩⟩
  rw [h m hm]
  simp [cuspFormDatum, ArtinGaloisProofs.e_tw.sat_eq (chF t).cusp.ne (normCharacterForm_satake t v), ps, Complex.cpow_mul_nat]
end ArtinSoluble.X.A12
