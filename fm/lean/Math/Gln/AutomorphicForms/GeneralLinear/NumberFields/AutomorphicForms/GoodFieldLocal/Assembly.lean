import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.ArtinRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Conductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.ArtinExponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.FunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.ArtinCuspidality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Theorem

open NumberField RamanujanSelberg

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent

theorem s_end : St_end := by
  intro l1 l2 l3 l4 l5 l6 l7 l8 l9 _ l11 l12 C
  have api (K : Type) [Field K] [NumberField K] : LocalRootRules K := s_lr K (unr K)
  obtain ⟨M, ι, cq, ⟨P⟩⟩ := l5 l1 (l2 l1) l3 (l4 l1) C
  have fd := l6 l3 M
  obtain ⟨n, A, g, ok, a⟩ := l7 M P fd
  have li := l9 l8 M P A fd n g ok
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨κ, hκ⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hκ E).1.some
  let F := frame4 C hE hA Λ hκ.choose_spec.1 hκ.choose_spec.2
  have eQ : Main.Everywhere ℚ := (rationalFieldConclusion_holds F.toFrame).2.1
  have ir (K : Type) [Field K] [NumberField K] (k : GoodField K) : ArtinIrreducible K := ((endInf F K).1 k.1 k.2).2.2.2 (I.galois hE hA hκ (Λ K))
  refine ⟨archimedeanParameterUniqueness_holds s_weil s_shifts api, Pol.main api, M.fam, A, quarter fd (li ℚ goodField_rat).1.1 (li ℚ goodField_rat).1.2.1 (ir ℚ goodField_rat) C.cover, fun K _ _ k => ?_⟩
  obtain ⟨fu, as, id, bc, i⟩ := li K k
  obtain ⟨ws, wf, -⟩ := whole eQ K (unr K) k.1
  have u := l12 (l11 M fd) M fd K
  have co : Link.Corollaries K := AllFieldCorollaries.corollaries (C.coverK k.1 k.2) (AllFieldCorollaries.converse fun L _ _ Θ hE α => by
    obtain ⟨X, e⟩ := C.frame L Θ hE
    have h := ((endAll X K).1 k.1 k.2).1 α
    rwa [e] at h)
  have c := conductor_of_goodField EpsilonFactors₂.eqnApi EpsilonFactors₂.s_codim (EpsilonFactors₂.s_mass EpsilonFactors₂.s_codim) EpsilonFactors₂.s_zeta EpsilonFactors₂.herbrandIntegralFormula_holds M cq fd.rules fd.named fd.well k
  have th [RankinSelbergDefinitions.AdeleTopologyProperties K] := EpsilonFactors₂.three eQ (EpsilonFactors₂.base_of (unr ℚ) (whole eQ ℚ (unr ℚ) goodField_rat.1).1) K (EpsilonFactors₂.base_of (unr K) ws) k.1
  have eq [RankinSelbergDefinitions.AdeleTopologyProperties K] := equal EpsilonFactors₂.s_codim fd.rules fd.named fd.well fd.good k th.1 th.2.2 (EpsilonFactors₂.s_deep EpsilonFactors₂.s_lift K th.1.2.1) c
  have ev := everywhere F fd k fu.1 fu.2.1
  refine ⟨⟨i, u, fd.sph K k, a K k ws⟩, (fd.named K).1, fun R i' γ Y h => ?_, ⟨th.1.2.1.loc, th.2.1, th.2.2, fun R i' Y γ h p t v hv => ?_⟩, fun γ w => ?_, id, bc, fu, as,
    ⟨strongArtin fd k fu.1 fu.2.1 ws wf (cuspidal co), artinType fd k fu.1 fu.2.1 (ir K k) ev, ev⟩,
    fun K _ _ p t Y γ h o => ⟨fd.char K p t Y γ h o, fun v => fd.factor K p t v γ ((api K).sat Y γ h).1 o⟩, ok⟩
  · obtain ⟨a, a0, ha, e⟩ := c γ Y h
    refine ⟨a, a0, fun p t v hv => ?_, e⟩
    have := u _ R i i' p t γ ((api K).sat Y γ h).1
    rw [EpsilonFactors₂.codim_congr this, EpsilonFactors₂.artin_congr this]; exact ha p t v hv
  · rw [EpsilonFactors₂.artin_congr (u _ R i i' p t γ ((api K).sat Y γ h).1)]
    exact eq Y γ h p t v hv
  · have := Main.Top.s_Ra_adelesLocallyCompact K
    exact hasEquation fd ws th.2.2 eq w

end GeneralLinearForms.GoodFieldModel
