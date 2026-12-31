import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.EigenPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CuspClassRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weights_zero_or_one : WeightsZeroOrOne p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hL V H k φ hV hH hH0 h0 hφ
  obtain ⟨g', m, α', β', y, hM, hC, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.openSubgroupTypeWithCusps_of_singleRelation p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_main p)
    (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.cuspidalFormNondegenerate_holds p) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_main p) F g n α β x hyp.1.2.2.1 hyp.2.1 V hV ⟨0, hyp.2.1.1⟩
  obtain ⟨H1, h10, ρ1, hρ1, hyp1, -, -⟩ := restrictionToOpenSubgroup_holds₃ p H0 F ρ g n α β x hyp V g' (m + 1) α' β' y hV hM hC
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hL1 : HasHodgeTateWeightsLeOne p ρ1 ⊤ := by
    obtain ⟨H2, hHo, -, -, hdec⟩ := hL ((⊤ : Subgroup V).map V.subtype) (isOpen_map_subtype_of_isOpen₂ hV ⊤ isOpen_univ)
    refine ⟨H2 ⊓ H1, hHo.inter hyp1.1.2.1, inf_le_right,
      fun σ _ u => ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩, fun φ' hφ' => ?_⟩
    obtain ⟨l, c, ψ, w, hψ, he⟩ := hdec _ (isHom_comp_ofMapSubtype p ⊤ hφ')
    refine ⟨l, c, fun i u => ψ i (toMapSubtype ⊤ u), w,
      fun i => ⟨eig_up p (h10 := h10) ρ1 hρ1 inf_le_left (hψ i).1, (hψ i).2⟩, ?_⟩
    funext u
    exact congrFun he (toMapSubtype ⊤ u)
  refine wt_w_top hyp1 hL1 hH (φ := fun u => φ u) (fun h => h0 (funext fun v => ?_))
    ⟨⟨hφ.1.1.comp continuous_subtype_val, fun u v => hφ.1.2 u v⟩, fun σ hσ u _ => ?_⟩
  · exact congrFun h ⟨v, Subgroup.mem_top v⟩
  · have h' : ρ ⟨σ, h10 σ.2⟩ ((u : V) : F) ∈ V := hρ1 σ u ▸ (ρ1 σ u).2
    refine Eq.trans ?_ (hφ.2 ⟨σ, h10 σ.2⟩ hσ u h')
    exact congrArg φ (Subtype.ext (hρ1 σ u))

end
end AbsoluteGrothendieck.CurveSurfaceGroup
