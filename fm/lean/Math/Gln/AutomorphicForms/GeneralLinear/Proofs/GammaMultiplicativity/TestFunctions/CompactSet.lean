import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.Continuity

open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.CompactSet₂

theorem main : GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.St_cmp → BallOfRadiusHalfInclusion := by
  intro _ hcmp k _ _ m o h1 h2
  exact GeneralLinearForms.Proofs₂.FactorisationAtPlaces.baseSet_subset_omega_two (hcmp k m) ⟨h1, h2⟩

end GeneralLinearForms.Proofs₂.CompactSet₂
