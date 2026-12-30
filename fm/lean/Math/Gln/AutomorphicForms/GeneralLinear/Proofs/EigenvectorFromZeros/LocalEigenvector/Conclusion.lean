import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.DataExistence
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalEigenvectorConclusion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

theorem main : ExistsLocalZetaIntegralData → SeriesAgreeOnMirabolicLocus → AutomorphicGluingExists → WhittakerRayVectorExists → LocalZetaOfWhittakerRayVector → WhittakerRays.St_ml1 := by
  intro rdy m5 m6 m7a m7 k _ _ _ _ v hP hk m a S l E α hm hA hb hl hE hR hα hN
  obtain ⟨J, rfl⟩ : ∃ J, m = J + 1 := ⟨m - 1, by omega⟩
  obtain ⟨X, T, u₀, δ, ϖ₀, c, P, Φ₀, hv, hXα, hB, hD, hV, hT, hvT, hTS, hK, hPz, hS, hW, hPn⟩ :=
    rdy k J v hP hk a S l E α (by omega) hA hb hl hE hR hα hN
  have e5 := m5 k (J + 1) X T u₀ δ ϖ₀ hm hB hD hV hT hvT hTS hK hPz
  obtain ⟨Φ', hmg, hinv, hlev, hsat, hYP⟩ := m6 k (J + 1) X a hB hD e5 hS
  obtain ⟨M₃, Φ₃, h3, hne, hmg3, hsat3⟩ := m7a k J X c P Φ₀ a Φ' hB hW hPn hmg hinv hlev hsat hYP
  have := m7 k J X.S X.v X.ϖ M₃ c X.α a Φ₃ h3 hne hmg3 hsat3
  rw [hv, hXα] at this
  exact this

end GeneralLinearForms.Proofs₂.LocalEigenvectorConclusion
