import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.OpenStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

namespace AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isOpen_map_padicAbsGaloisGroup {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    (pr : D →* padicAbsGaloisGroup p) (hc : Continuous pr) (ho : IsOpen (pr.range : Set (padicAbsGaloisGroup p))) (D0 : Subgroup D)
    (hD0 : IsOpen (D0 : Set D)) : IsOpen ((D0.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  have hcl : IsClosed ((D0.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact ((D0.isClosed_of_isOpen hD0).isCompact.image hc).isClosed
  have : Finite (D ⧸ D0) := Subgroup.quotient_finite_of_isOpen D0 hD0
  have : D0.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (D0 ⊔ pr.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (padicAbsGaloisGroup p ⧸ pr.range) := Subgroup.quotient_finite_of_isOpen pr.range ho
  have : pr.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (D0.map pr).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl

theorem towerGroup_has_no_node : TowerGroupHasNoNode₂ p := by
  intro hp F1 _ _ _ _ _ _ g1 n1 α1 β1 y KK _ _ af D _ _ _ _ pr Φ κ hP hM hGT hAr hκ c hc hcu
  rintro ⟨S, hS⟩
  obtain ⟨G1, ρ1, M, _, _, _, _, _, b, S', ρ, a, ε, x, θ0, ac, hX, galoisSubgroup_isOpen, hcyc, hlk, -⟩ :=
    ProfiniteSurfaceGroupLocal.Tr.tr_side hp ProfiniteSurfaceGroupLocal.curve_group_quotient_holds (CurveSurfaceGroup.curveGroupExists_holds p) (CurveSurfaceGroup.w86_Sec p) (CurveSurfaceGroup.w86_Rho p) (ProPCurveIsomorphisms.place_stabilisers_holds p)
      (fun M _ _ _ _ _ => ClassGroupPTorsion.unramifiedQuotientGenusBound_holds₃ p (L0.Qb p) M) hP hM hGT hAr hκ
  have hi : Function.Injective af :=
    (injective_iff_map_eq_one af).2 fun f h => (Subgroup.mem_bot).1 ((hGT.2.1 f).1 h)
  obtain ⟨St, hSo, hSt⟩ := exists_open_subgroup_fixing_conjCyc_class κ (continuous_induced_conjugation_action af hGT.1.2 hi Φ hAr.2.2.2.1 κ hκ) hc S hS
  have hNS := SmoothCurveNoNode.smoothCurveGroupNoNode_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p) hp G1 F1 ρ1 g1 n1 x galoisSubgroup_isOpen hM.1 hM.2.1
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S', ρ, a, ε, hX⟩
  refine hNS c hc ?_ ⟨St.map pr, isOpen_map_padicAbsGaloisGroup p pr hAr.1 hAr.2.1 St hSo, fun σ hσ => ?_⟩
  · rintro ⟨j, t, ht⟩
    obtain ⟨s, hs⟩ := conjCyc_symm₂ (show ConjCyc (x j) (y j) from hcyc j)
    refine hcu ⟨j, t * s, ?_⟩
    have := cyc_conj_eq_cyc_conj t hs
    rw [this] at ht
    rwa [show t * s * y j * (t * s)⁻¹ = t * (s * y j * s⁻¹) * t⁻¹ by group]
  · obtain ⟨d, hd, e⟩ := hσ
    obtain ⟨u, hu⟩ := hlk σ d e
    exact conjCyc_trans (hSt d hd) ⟨u, by rw [hu]⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
