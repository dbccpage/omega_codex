import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.Openness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.NotAllFree


namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem unramifiedTowerNotFree_of_puncturedCurve_atEveryPrime (hB : PuncturedTowerCurveAtEveryPrime p) (hC : Core_Cut_atEveryPrime p) : UnramifiedTowerNotFreeAtEveryPrime p := by
  intro X0 A0 T0 hU hT hFr
  obtain ⟨X, f, hf, hD, hN⟩ := exists_map_not_all_freeP_atEveryPrime hB hC T0 hU hT
  refine hN fun H hH hk => ?_
  have hDc : IsClosed (T0.D : Set X0.F) := T0.D_closed
  have : CompactSpace T0.D := isCompact_iff_compactSpace.1 hDc.isCompact
  have hle : H.map f ≤ T0.D := hD ▸ Subgroup.map_le_range f H
  have ho : IsOpen (((H.map f).subgroupOf T0.D : Subgroup T0.D) : Set T0.D) := by
    have h1 : IsClosed (f '' (H : Set X.F)ᶜ) := (hH.isClosed_compl.isCompact.image hf).isClosed
    convert (h1.preimage (continuous_subtype_val (p := (· ∈ T0.D)))).isOpen_compl using 1
    ext ⟨d, hd⟩
    obtain ⟨y, rfl⟩ : d ∈ f.range := hD ▸ hd
    constructor
    · rintro ⟨v, hv, e⟩ ⟨v', hv', e'⟩
      refine hv' ?_
      have h2 : v⁻¹ * v' ∈ H := hk (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, show f v = f y from e, show f v' = f y from e', inv_mul_cancel])
      simpa using H.mul_mem hv h2
    · intro h2
      by_contra h3
      exact h2 ⟨y, fun h4 => h3 ⟨y, h4, rfl⟩, rfl⟩
  have h5 := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p T0.D (AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p X0.proP T0.D) hFr _ ho
  refine freeP_of_continuous_mulEquiv ((Subgroup.subgroupOfEquivOfLe hle).trans Subgroup.topEquiv.symm) ?_ ?_ h5
  · exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  · exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

theorem unramifiedTowerGroupOpen_of_puncturedCurve_atEveryPrime (hB : PuncturedTowerCurveAtEveryPrime p) (hC : Core_Cut_atEveryPrime p) : OpenGroupStatementAtEveryPrime p := by
  intro X0 A0 g a b T0 hS hU hT
  by_contra hno
  obtain ⟨X, f, hf, hD, -⟩ := exists_map_not_all_freeP_atEveryPrime hB hC T0 hU hT
  exact unramifiedTowerNotFree_of_puncturedCurve_atEveryPrime hB hC X0 A0 T0 hU hT (AbsoluteGrothendieck.ProPTreeDecomposition.Top.freenessStep_holds p X0.F g a b X0.proP hS T0.D T0.D_closed hno
    (hD ▸ finiteDimensional_range_of_freeP f hf X.hyp.1.2.2.2.1))

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
