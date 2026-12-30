import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupSignature
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.OpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
variable (p : ℕ) [Fact p.Prime]

theorem rankStatement_holds : Rank_Cut := ProLQuotients.gr_rank fun l _ => PuncturedLineInertia.freeness_holds₅ l
theorem profiniteSurfaceGroupLocal_Num : Num_Cut p := ProLQuotients.gr_num p
theorem openSubgroup_riemannHurwitz_holds : Sub_Cut := RiemannHurwitz₂.openSubgroup_riemannHurwitz_of_place_orbits place_orbits_holds
theorem profiniteSurfaceGroupLocal_End : End_Cut p := Tr.tr_end p curve_group_quotient_holds profiniteSurfaceGroupLocal_Nu
theorem isomorphismStatement_holds : Iso_Cut p := FieldAction₂.ac_iso p largest_proL_quotient_holds (malnormality_holds p) openSubgroup_riemannHurwitz_holds (profiniteSurfaceGroupLocal_Num p) (transportStatement_holds p)
theorem faithfulActionStatement_holds : FaithfulActionStatement p := FaithfulAction.faithfulActionStatement_of_intermediate p profiniteSurfaceGroupLocal_Fr largest_proL_quotient_holds rankStatement_holds
theorem perfectnessStatement_holds : PerfectnessStatement := PerfectKernel₂.perfectness_main largest_proL_quotient_holds rankStatement_holds place_orbits_holds absoluteGalois_surjection_holds riemannHurwitzOpenSubgroup_holds
  fun l _ k _ _ _ M _ _ _ _ _ => ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ l k M
theorem character_cusp_values_holds : Val_Cut := CuspValues.character_values_on_cusp_elements
theorem openSubgroupProPQuotientType_holds : OpenSubgroupProPQuotientType p := ProPQuotientSignature.openSubgroupProPQuotientType_of_markingTheorem p profiniteSurfaceGroupLocal_Fr largest_proL_quotient_holds rankStatement_holds character_cusp_values_holds (CurveSurfaceGroup.cupProductNondegenerate_holds p) (CurveSurfaceGroup.markingTheorem_holds₄ p)
theorem comparisonStatement_holds : ComparisonStatement p := QuotientComparison.cm_cmp p (faithfulActionStatement_holds p) (malnormality_holds p) (profiniteSurfaceGroupLocal_Num p) (openSubgroupProPQuotientType_holds p) largest_proL_quotient_holds profiniteSurfaceGroupLocal_Fr
  rankStatement_holds place_orbits_holds absoluteGalois_surjection_holds ProPCurveIsomorphisms.riemannHurwitzWithPoints_holds (DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) fun k _ _ _ M _ _ _ _ _ => ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ p k M
theorem weakHypothesesSuffice_holds : WeakStatement p := SufficientConditions.weakHypothesesSuffice_of_quotientType p largest_proL_quotient_holds (openSubgroupProPQuotientType_holds p) (PuncturedLineInertia.proPPadicPowers_holds₂ p)
theorem localTheoremMarkedQuotient_holds : LocalTheoremMarkedQuotient p := fun hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 =>
  TowerChain.as_core p (CrossedProductExtension.localTheoremOneCusp_holds₂ p) profiniteSurfaceGroupLocal_Fr largest_proL_quotient_holds (field_action_holds p) (comparisonStatement_holds p) (larger_normal_subgroup_fixedField_holds p) (isomorphismStatement_holds p) (malnormality_holds p)
    (malnormality_statement_closed p) (towerChainUnion_holds p) (profiniteSurfaceGroupLocal_End p) perfectnessStatement_holds False False.elim hp a1 a2 a3 a4 a5 a6 a7 a8
theorem localTheoremAlgebraicForm_holds : LocalTheoremAlgebraicForm p := fun hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7 a8 =>
  localTheoremMarkedQuotient_holds p hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7 fun N hN => (a8 N hN).imp fun U h =>
    ⟨h.1, h.2.1, weakHypothesesSuffice_holds p hp Γ E π g n α β x U a1 a2 a3 a4 a5 a6 a7 h.2.1 h.2.2⟩
theorem isGaloisGroupUnramifiedOutside_holds : IsGaloisGroupUnramifiedOutside p := fun hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7 a8 =>
  TowerChain.as_core p (CrossedProductExtension.localTheoremOneCusp_holds₂ p) profiniteSurfaceGroupLocal_Fr largest_proL_quotient_holds (field_action_holds p) (comparisonStatement_holds p) (larger_normal_subgroup_fixedField_holds p) (isomorphismStatement_holds p) (malnormality_holds p)
    (malnormality_statement_closed p) (towerChainUnion_holds p) (profiniteSurfaceGroupLocal_End p) perfectnessStatement_holds True (fun _ => profiniteSurfaceGroupLocal_Full p) hp a1 a2 a3 a4 a5 a6 a7
    fun N hN => (a8 N hN).imp fun U h =>
      ⟨h.1, h.2.1, weakHypothesesSuffice_holds p hp Γ E π g n α β x U a1 a2 a3 a4 a5 a6 a7 h.2.1 h.2.2⟩

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
