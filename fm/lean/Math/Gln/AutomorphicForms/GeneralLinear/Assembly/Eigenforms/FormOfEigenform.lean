import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical Matrix.Norms.Operator

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.TwistCentralCharacter

theorem formOfEigenformImplication_holds : FormOfEigenformImplication := by
  intro cen cu n hn E
  haveI := s_Ra_adelesLocallyCompact ℚ
  refine ⟨⟨n, hn, E.φ, (adelicAnalysis_cusp_holds ℚ n E.φ).2 E.cusp.cont (cu n E.φ E.cusp) (cen n hn E) E.cusp.bdd E.cusp.ne⟩, fun v hv => ?_⟩
  have hs := E.sat v hv
  refine ⟨by simp [Eigenform.params], hs.unr, fun ϖ hϖ i hi g => ?_⟩
  show hecke v (blockScalarDiagonal i ϖ) E.φ g = √(q v) ^ (i * (n - i)) * (E.params v).esymm i * E.φ g
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [((s_Ve_uniformiserAndDetCompatibility ℚ n v).2.2.2.2.2 E.φ ϖ hs.unr g).2, esymm_zero', zero_mul, pow_zero, one_mul, one_mul]
  · rw [Eigenform.params, Finset.esymm_map_val]
    exact hs.eig ϖ hϖ i h0 hi g

end GeneralLinearForms.LanglandsGroupStatements
