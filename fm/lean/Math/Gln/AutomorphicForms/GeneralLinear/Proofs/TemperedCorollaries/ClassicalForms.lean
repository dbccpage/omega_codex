import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.ClassicalMaassForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Conclusions
import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.MaassParameter
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal
import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedCorollaries_ends2
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem main : AdelicAnalysis.AdelesLocallyCompact → SphericalVectors.St_sph → ClassicalMaassForms.SphericalImpliesMaassJacquetShalika → ClassicalMaassForms.St_Cl → ClassicalHecke.MaassFormHasAdelicCuspForm → LaplaceEigenvalues.CuspidalLaplaceEigenvalueBound → WhittakerExponentBound.St_t10 → WhittakerRays.St_sph → ExactTransfers.ClassInfinitesimalCharacterUnique₂ → TemperedCorollaries.ClassicalMaassFormsStatement := by
  intro adl sph js cl cl1 lge t10 ray inU
  have h1 : ClassicalForms.ClOf HalfIntegralExponents (ClassicalForms.ImpliesPurelyImaginary fun n _ => TemperedAlmostEverywhereInRank ℚ n) := fun hT n N l φ h hF z hz => by
    obtain ⟨-, f, S, a, e, -, ha, h2⟩ := cl n N l φ h
    obtain ⟨g, l', g1, g2, g3⟩ := hT ℚ f (hF f e (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, ha v hv⟩)) (algebraMap ℚ ℂ)
    obtain ⟨m, hm⟩ := g3 z (inU ℚ f g _ _ _ g1 (h2 _).2 g2 ▸ hz)
    obtain ⟨h2, h3⟩ := abs_lt.1 ((js sph trivial n N l φ h).1 z hz)
    have h4 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h5 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    rw [show m = 0 by omega] at hm
    simpa using hm
  refine ⟨h1, lge _ _ (js sph) h1, fun h0 n N χ l φ m c h hF hc => ?_⟩
  have := adl ℚ
  obtain ⟨f, S, a, e, -, ha, -, h2, -⟩ := cl1 n N χ l φ h
  have hE : Eigen f := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, ha v hv⟩
  simpa using h2 m c 0 hc fun v hv z hz => t10 h0 ℚ v f 0 z ((hF f e hE).mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) (ray ℚ v f _ hE (ha v hv) z hz)

end GeneralLinearForms.Proofs₂.TemperedCorollaries_ends2
