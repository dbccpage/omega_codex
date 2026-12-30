import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.Connectedness
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
set_option autoImplicit false
noncomputable section
open ArtinSoluble.P PadicHodge Filter Topology

theorem ArtinGalois.PadicHodgeTateDualityStatements.wtLogC_holds : ArtinGalois.PadicHodgeTateDualityStatements.WtLogC := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.WtLogC ArtinGalois.PadicLogIdentityTheorem.WtLog
  intro q _ σ _ π H χ s _ _
  classical
  unfold ArtinSoluble.P.wt
  congr 1
  funext g
  simp only [ArtinSoluble.P.along, ArtinGalois.DualNumberPointsTangent.lamHom]
  rw [padicLog_char_eq_sum χ (π g)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  simp [ArtinSoluble.P.coord]
