import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.FrobeniusEigenvalues
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
noncomputable section

theorem ArtinGalois.ComparisonReductions.nCycAdm_holds : ArtinGalois.ComparisonReductions.NCycAdm := by
  unfold ArtinGalois.ComparisonReductions.NCycAdm
  intro L2 L hB F K _ _ _ _ _ hF hK _ _
  obtain ⟨a, ε, r, hL⟩ := L.fn.1.1.2.2.1
  have h := ((L.fn.1.2.2 a ε r hL).2.2.1 F hF).2.2.2.2 K hK
  exact ⟨fun f hs => ArtinGaloisProofs.CyclicAdmissibilityWeights.exists_baseChange₂ L2 hB.1 hB.2.2 L.ck.1.2.1 L.ck.2.1.2.2.1 L.fn.1.1 hL h.2 f hs,
    fun f hs => ArtinGaloisProofs.CyclicAdmissibilityWeights.ind_ex' L2 hB.1 hB.2.2 L.ck.1.2.1 L.ck.2.1.2.2.1 L.fn.1.1 hL h.1 f hs⟩
