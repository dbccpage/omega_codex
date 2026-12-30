import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FreyCurve.FreyData
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FreyCurve.TorsionGaloisIrreducibility
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FreyCurve.Ramification
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Valuations.DiscreteValuationRingComap

theorem ValuationSubring.isDiscreteValuationRing_comap_of_liesOverPrime
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L]
    (A : ValuationSubring (AlgebraicClosure ℚ)) {q : ℕ} (hq : q.Prime) (hA : A.LiesOverPrime q) :
    IsDiscreteValuationRing (A.comap (algebraMap L (AlgebraicClosure ℚ))) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_isDiscreteValuationRing_comap_of_liesOverPrime.solution
