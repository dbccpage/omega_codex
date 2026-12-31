import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CappedGroup.HomomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.CuspClassExponent

namespace AbsoluteGrothendieck.NodalSurfaceGroup.Fn
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fn_ext {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) (hSu : Surf p (⊤ : Subgroup F)) {D : Subgroup F}
    (hD : IsClosed (D : Set F)) (hFD : IsFreeProP p (⊤ : Subgroup D)) (U' : Subgroup D) (hU' : IsOpen (U' : Set D))
    (φ : U' → ℂ_[p]) (hφ : isContinuousHomToCp p U' φ) :
    ∃ (U : Subgroup F) (ψ : U → ℂ_[p]) (hle : ∀ u : U', ((u : D) : F) ∈ U), IsOpen (U : Set F) ∧
      isContinuousHomToCp p U ψ ∧ ∀ u : U', ψ ⟨u, hle u⟩ = φ u := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨h, a, ha⟩ := OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p D (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP D) hFD U' hU'
  have hU'c : IsClosed (U' : Set D) := U'.isClosed_of_isOpen hU'
  have hGc : IsClosed ((U'.map D.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact (hU'c.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨U, hUo, hGU, -, hext⟩ := ClosedSurfaceGroups.CappedGroupWeights₂.homExtendsToOpenSubgroup_holds p F hP hSu (U'.map D.subtype) ⊤ hGc (by simp) le_top
    (finiteDimensional_characters_map_subtype p hU'c ha)
  choose l hl hlv using fun j : Fin h => SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (SecondMomentDistributions.MM.gen_of_free p ha)
    (fun i => if i = j then (1 : ℤ_[p]) else 0)
  choose L hL hLl using fun j : Fin h => hext (subgroupExtendByZero p D (l j)) (isHom_subgroupExtendByZero p (l j) (hl j))
  have hψ := fun j : Fin h => isHom_padicIntToPadicComplex_comp p U (L j) (hL j)
  refine ⟨U, fun u => ∑ j, φ (a j) * padicIntToPadicComplex₅ p (L j u), fun u => hGU ⟨u, u.2, rfl⟩, hUo,
    ⟨continuous_finsetSum _ fun j _ => continuous_const.mul (hψ j).1, fun u v => ?_⟩, fun u => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    exact congrArg _ ((hψ j).2 u v)
  · have h1 := congrFun (hom_eq_sum_smul_dual_of_free p U' hU' ha l hl hlv φ hφ) u
    rw [h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : ((u : D) : F) ∈ U'.map D.subtype := ⟨u, u.2, rfl⟩
    show φ (a j) * padicIntToPadicComplex₅ p (L j ((u : D) : F)) = φ (a j) * padicIntToPadicComplex₅ p (l j u)
    rw [hLl j _ hm, extendByZero_apply_coe]

end
end AbsoluteGrothendieck.NodalSurfaceGroup.Fn
