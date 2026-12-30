import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ParameterSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

namespace GeneralLinearForms.Proofs₂.EisensteinSeriesMain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem main : EisensteinFamilyOnVerticalLine → EisensteinGodementJacquetEquation → EisensteinAutomorphicOfTwoLines → AutomorphicForSumOfParameters := by
  intro hl hG hT k _ _ _ _ A i l S a b β β' Φ Φ' h0 hAr hne hU hA hA'
  obtain ⟨m, hm⟩ : ∃ m, i + l = m + 1 := ⟨i + l - 1, by omega⟩
  choose ω hω using hA.1.cen
  choose ω' hω' using hA'.1.cen
  obtain ⟨M, ε₀, Wf, Wf', R, C, r, E, E', cc, cc', R0, hM, w1, w2, L1, L2, c1, c2⟩ := hl k A i l m S a b Φ Φ' β β' ω ω' hm.symm hAr hne hU hA hA' hω hω'
  obtain ⟨Gl, F, W, D, T, cT⟩ := hG k A m l S a b β β' ω ω' M ε₀ Wf Wf' R C r E E' cc cc' hne hU R0 hM
    (fun u hu => ⟨by rw [Multiset.card_add, (hA.1.sat u hu).1.1, (hA'.1.sat u hu).1.1, hm], (hA.1.sat u hu).2, (hA'.1.sat u hu).2⟩) w1 w2 L1 L2 c1 c2
  rw [hm]
  exact hT k A (m + 1) S a b β β' _ Gl F W D (by exact_mod_cast R0) (fun u hu => ⟨(hA.1.sat u hu).2, (hA'.1.sat u hu).2⟩) T cT

end GeneralLinearForms.Proofs₂.EisensteinSeriesMain
