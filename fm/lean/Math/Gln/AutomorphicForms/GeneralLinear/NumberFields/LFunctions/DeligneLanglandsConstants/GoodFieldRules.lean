import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.Unconditional
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
namespace ArtinMapAndLocalConstantLaws
open GeneralLinearForms.GoodFieldModel GeneralLinearForms.Link GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.Main.Top

theorem model [Footing] : ∃ (M : GoodFieldModel.Model) (A : ArchFamily), GoodFieldModelHypotheses M ∧ Main.Everywhere ℚ ∧ ∀ (K : Type) [Field K] [NumberField K], GoodField K → LocalAt K M.fam A := by
  have C := Footing.core
  have api (K : Type) [Field K] [NumberField K] : LocalRootRules K := s_lr K (unr K)
  obtain ⟨M, ι, cq, ⟨P⟩⟩ := GoodFieldModel.s_model GoodFieldModel.s_member (GoodFieldModel.s_hecke GoodFieldModel.s_member) GoodFieldModel.s_lrInd (GoodFieldModel.s_name GoodFieldModel.s_member) C
  have fd := GoodFieldModel.localParametersOfInduction_holds GoodFieldModel.s_lrInd M
  obtain ⟨n, A, g, ok, a⟩ := GoodFieldModel.s_arch M P fd
  have li := GoodFieldModel.s_lifts GoodFieldModel.s_infty M P A fd n g ok
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨κ, hκ⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hκ E).1.some
  let F := frame4 C hE hA Λ hκ.choose_spec.1 hκ.choose_spec.2
  have eQ : Main.Everywhere ℚ := (rationalFieldConclusion_holds F.toFrame).2.1
  have ir (K : Type) [Field K] [NumberField K] (k : GoodField K) : ArtinIrreducible K := ((endInf F K).1 k.1 k.2).2.2.2 (Link.I.galois hE hA hκ (Λ K))
  refine ⟨M, A, fd, eQ, fun K _ _ k => ?_⟩
  obtain ⟨fu, as, id, bc, i⟩ := li K k
  obtain ⟨ws, wf, -⟩ := whole eQ K (unr K) k.1
  have u := GoodFieldModel.s_unique (GoodFieldModel.s_cut M fd) M fd K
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

theorem constants (eQ : Main.Everywhere ℚ) (K : Type) [Field K] [NumberField K] (k : GoodField K) [AdeleTopologyProperties K] [AdeleTopologyProperties ℚ] : EpsilonFactors₂.All K ∧ EpsilonFactors₂.Twist K ∧ EpsilonFactors₂.Inductive K := by
  have bQ := EpsilonFactors₂.base_of (unr ℚ) (whole eQ ℚ (unr ℚ) goodField_rat.1).1
  have a := (EpsilonFactors₂.three eQ bQ K (EpsilonFactors₂.base_of (unr K) (whole eQ K (unr K) k.1).1) k.1).1
  have aQ := (EpsilonFactors₂.three eQ bQ ℚ bQ goodField_rat.1).1
  have tw := EpsilonFactors₂.s_twist K a.2.1 (EpsilonFactors₂.explicitGodementJacquetStep_holds EpsilonFactors₂.s_side EpsilonFactors₂.s_lift K)
  exact ⟨a, tw, EpsilonFactors₂.s_ind EpsilonFactors₂.s_lift K a aQ (((inverseRootsTwistInduction_holds K).2 a.1.2.1).2 bQ.2.1 k.1) tw (EpsilonFactors₂.s_twist ℚ aQ.2.1 (EpsilonFactors₂.explicitGodementJacquetStep_holds EpsilonFactors₂.s_side EpsilonFactors₂.s_lift ℚ))⟩

end ArtinMapAndLocalConstantLaws
end GeneralLinearForms.Deligne
