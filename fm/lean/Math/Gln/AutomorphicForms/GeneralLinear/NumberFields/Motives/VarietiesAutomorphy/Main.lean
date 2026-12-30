import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Automorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromGeometry

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

theorem VarietiesAutomorphy.au {K : Type} [Field K] [NumberField K] {a : Sys K} (h : IsWeaklyAutomorphic a) : V.IsSumOfCuspidalSatake a := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  choose f hf using fun i => (hc i).1
  exact ⟨Fin r, inferInstance, f, S.eventually_cofinite_notMem.mono fun v m => ⟨(c · v), fun i => hf i v m, e v m⟩⟩

theorem joinVarietiesAt_of (C : VarietiesAreParameters) (hG : A.Geo) : JoinVarietiesAt := by
  intro t Q F hK hC K _ _ d c S hS
  obtain ⟨L, _, _, Θ, hE, h⟩ := C
  obtain ⟨-, -, -, b⟩ := best_of hG t Q F hK hC
  obtain ⟨⟨-, wa, ends, -⟩, -⟩ := b K
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have X := Best.frame4 (A.real A.s_ind ((AdelicTransferComparison.toBoth t).2 ℚ GaussianRationalField).1) hK hC (Best.baseChange_of_C6 ((b ℚ).1.2.2.2.2 GaussianRationalField).2) (b ℚ).1.1 (b GaussianRationalField).1.1 hE hA
    (fun E _ _ => (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some) hι.choose_spec.1 hι.choose_spec.2
  exact ⟨(h K d c S hS).1, fun α x j l => (VarietiesAutomorphy.au ((wa L Θ hE _).1 ((h K d c S hS).2 α x j l))).auto X.toFrame ends.1 ends.2.2.1⟩

end GeneralLinearForms.Link
