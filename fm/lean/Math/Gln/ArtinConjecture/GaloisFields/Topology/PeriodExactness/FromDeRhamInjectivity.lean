import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PeriodExactness
import Gln.ArtinConjecture.GaloisFields.Topology.PeriodExactness.CycleCondition
set_option autoImplicit false
theorem ArtinGalois.PeriodExactnessFromDeRham.perExactJ_holds : ArtinGalois.PeriodExactnessFromDeRham.PerExactJ := by
  unfold ArtinGalois.PeriodExactnessFromDeRham.PerExactJ
  exact fun h => ArtinGaloisProofs.PeriodExactness.periodExact_of_deRhamInjective h
