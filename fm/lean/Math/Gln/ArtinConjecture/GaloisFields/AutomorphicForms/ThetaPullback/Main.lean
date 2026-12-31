import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.LatticeEmbedding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.AdelicSchwartzDecomposition
set_option autoImplicit false
open NumberField Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z

theorem pullN_of_polHi_of_polLo (hHi : PolHi) (hLo : PolLo) : ArtinGalois.Z.PullbackHasSumOfTheta := by
  unfold ArtinGalois.Z.PullbackHasSumOfTheta ArtinGalois.Z.PullbackHasSum ForallSetups
  intro hT K _ _ N X
  refine ⟨isPol_ex X hHi hLo, fun P φ a a' v' v hP hφ => ?_⟩
  have hG := good_of X adP_holds scaledIntegralEmbeddingIsLattice_holds hHi hLo P hP φ hφ a a' v' v
  exact ⟨hG, fun x hx x' hx' => ⟨form_dom X x x' hx hx', fun w => hasSum_main X hT P hP φ a a' v' v hG x x' hx hx' w⟩⟩

end ArtinGaloisProofs.z6pull

theorem ArtinGalois.Z.pullM_holds : ArtinGalois.Z.PullM := by
  unfold ArtinGalois.Z.PullM
  intro hHi hLo
  exact ArtinGaloisProofs.z6pull.pullN_of_polHi_of_polLo hHi hLo
