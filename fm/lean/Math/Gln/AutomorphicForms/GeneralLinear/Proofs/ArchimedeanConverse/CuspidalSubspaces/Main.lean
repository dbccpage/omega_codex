import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.OrthogonalVanishing

open NumberField IsDedekindDomain RamanujanSelberg MeasureTheory

namespace GeneralLinearForms.Proofs₂.ConverseCuspidalSubspaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

theorem main : ConverseTheoremPreliminaries.St_spec → ClosedStableFunctionSpace → PureFormNonzeroIntegral → BandIntegralVanishing → St_AB := by
  intro hsp h1 h2 h3 k _ _ _ _ A m h0 D X χ M₀ hX hc hcu hli hty hyp
  refine hsp k m h0 D hc hcu hli ?_
  intro φ hφ a b hP
  by_contra hne
  obtain ⟨M, v, hv, hb⟩ := h2 k m h0 D X χ M₀ φ hφ a b hX hc hcu.1 hli hty hP hne
  obtain ⟨𝒰, hCS, hmem⟩ := h1 k ⟨m, h0, φ, hφ⟩ M X χ M₀ hX
  refine hb (h3 k A ⟨m, h0, φ, hφ⟩ D M 𝒰 hc hcu.1 hli hCS ?_ v ((hmem v).2 hv) a b)
  intro 𝒰' L hle hCS' hL hMd κ hK w hw F hF a' b'
  exact hyp φ hφ M 𝒰' L hCS' (fun u hu => ((hmem u).1 (hle hu)).2.2.2) hL hMd κ hK w hw F hF a' b'

end GeneralLinearForms.Proofs₂.ConverseCuspidalSubspaces
