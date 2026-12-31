import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.Action
noncomputable section
open Classical
open PadicSections.G.TiltConstruction in
theorem PadicSections.G.SectionDatumSenTheory.tilt_Tx_holds : PadicSections.G.SectionDatumSenTheory.ExistsTilt₂ := by
  intro l _ C _ hB
  obtain ⟨hu, hc, ha, hl⟩ := hB
  have hl1 : 1 < l := (Fact.out : l.Prime).one_lt
  haveI : Fact ¬ IsUnit (l : ball C) := ⟨ball_not_unit hl1 hl⟩
  haveI : IsAdicComplete (Ideal.span {(l : ball C)}) (ball C) := ball_complete hl1 hl
  exact ⟨TiltField₂ C l, inferInstance, inferInstance, TiltValuationSubring, sh, th,
    { mem := mem_Ov_iff_norm_le_one, th := ⟨th_teich, th_norm⟩, perf := perf, sys := sys_holds hl,
      act := fun γ hγ => act_holds γ hγ }⟩
