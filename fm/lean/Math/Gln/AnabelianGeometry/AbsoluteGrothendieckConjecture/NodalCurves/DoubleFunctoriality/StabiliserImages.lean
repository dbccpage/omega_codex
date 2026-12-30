import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.InducedClassMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Reduction

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fn_prop {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F']
    (φ : F ≃* F') (hφ : Continuous φ) (hP : ProP p F) : ProP p F' := by
  intro N hN hn
  obtain ⟨m, hm⟩ := hP (N.comap φ.toMonoidHom) (hN.preimage hφ) (hn.comap _)
  exact ⟨m, by rw [← Subgroup.index_comap_of_surjective N (f := φ.toMonoidHom) φ.surjective]; exact hm⟩

theorem mv2_main : EdgeClassIsoMapsStabilisers p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t F' _ _ _ _ _ _ k' c' V' _ _ _ _ _ _ o' t' φ ε
    hP hS hT hM hN hT' hφ hcc v
  choose γ hγ using hcc
  have hφ1 : Continuous φ.toMonoidHom := hφ
  have hφe : Continuous φ.toEquiv := hφ
  have hφs : Continuous φ.symm.toMonoidHom := hφe.continuous_symm_of_equiv_compact_to_t2
  have hP' : ProP p F' := fn_prop p φ hφ hP
  have h1 : ∀ s, ∀ z ∈ Cyc (c s), (γ s)⁻¹ * φ.toMonoidHom z * γ s ∈ Cyc (c' (ε s)) := by
    intro s z hz
    rw [← mem_cyc_conj_iff₂, ← hγ s]
    exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem φ.toMonoidHom hφ1 hz
  have h2 : ∀ s, ∀ z ∈ Cyc (c' (ε s)),
      (φ.symm (γ s)⁻¹)⁻¹ * φ.symm.toMonoidHom z * φ.symm (γ s)⁻¹ ∈ Cyc (c s) := by
    intro s z hz
    have h3 : γ s * z * (γ s)⁻¹ ∈ Cyc (φ (c s)) := by
      rw [hγ s]
      exact conj_mem_cyc_conj₅ _ hz
    have h4 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem φ.symm.toMonoidHom hφs h3
    have e1 : φ.symm.toMonoidHom (φ (c s)) = c s := φ.symm_apply_apply _
    rw [e1] at h4
    have e2 : φ.symm.toMonoidHom (γ s * z * (γ s)⁻¹) =
        (φ.symm (γ s)⁻¹)⁻¹ * φ.symm.toMonoidHom z * φ.symm (γ s)⁻¹ := by
      simp
    rw [← e2]
    exact h4
  have h2' : ∀ s', ∀ z ∈ Cyc (c' s'), (φ.symm (γ (ε.symm s'))⁻¹)⁻¹ * φ.symm.toMonoidHom z *
      φ.symm (γ (ε.symm s'))⁻¹ ∈ Cyc (c (ε.symm s')) := by
    intro s'
    have h5 := h2 (ε.symm s')
    rwa [ε.apply_symm_apply] at h5
  let η : procyclicCosetSpace c ≃ₜ procyclicCosetSpace c' :=
    { toFun := classSpaceMap c c' φ.toMonoidHom ε γ h1
      invFun := classSpaceMap c' c φ.symm.toMonoidHom ε.symm (fun s' => φ.symm (γ (ε.symm s'))⁻¹) h2'
      left_inv := classSpaceMap_classSpaceMap c c' _ _ (fun x => φ.symm_apply_apply x) ε ε.symm
        (fun s => ε.symm_apply_apply s) _ _ (fun s => by simp) h1 h2'
      right_inv := classSpaceMap_classSpaceMap c' c _ _ (fun x => φ.apply_symm_apply x) ε.symm ε
        (fun s => ε.apply_symm_apply s) _ _ (fun s => by simp) h2' h1
      continuous_toFun := classSpaceMap_cont c c' _ hφ1 _ _ h1
      continuous_invFun := classSpaceMap_cont c' c _ hφs _ _ h2' }
  have hη : ∀ (z : F) e, η (z • e) = φ z • η e := classSpaceMap_smul c c' _ ε γ h1
  obtain ⟨e0, -⟩ | ⟨e0, -⟩ := hT.2.2.2.2.1 v <;>
  · obtain ⟨⟨u, hu, huc⟩, hfix⟩ := Top.coboundaryFixesVertex_holds₂ p F' k' c' V' o' t' hP' hT' (o' (baseEdge c' (ε e0.1)))
    have hcr : isCrossedMeasureMap p (fun z => measureTransport p η (u (φ z))) := by
      refine ⟨fun x y => ?_, fun f => ?_⟩
      · show measureTransport p η (u (φ (x * y))) = _
        rw [map_mul, huc.1, measureTransport_add, measureTransport_measureTranslate p η φ hη]
      · exact (huc.2 (homeomorphPullback₂ p η.symm f)).comp_continuous hφ
    obtain ⟨m, hm⟩ := Top.coboundaryOnStabilisers_holds p F g a b k c V o t hP hS hT hM hN _ hcr v
    have hcl : IsClosed (((stabilizer F v).map φ.toMonoidHom : Subgroup F') : Set F') := by
      rw [Subgroup.coe_map]
      have h5 : IsClosed ((stabilizer F v : Subgroup F) : Set F) :=
        isClosed_eq (continuous_id.smul continuous_const) continuous_const
      exact (h5.isCompact.image hφ1).isClosed
    have hb : ∀ x ∈ (stabilizer F v).map φ.toMonoidHom, u x = measureCoboundary p (measureTransport p η.symm m) x := by
      rintro _ ⟨z, hz, rfl⟩
      apply eq_of_measureTransport_eq p η
      show measureTransport p η (u (φ z)) = measureTransport p η (measureCoboundary p (measureTransport p η.symm m) (φ z))
      rw [measureTransport_coboundary p η φ hη, measureTransport_measureTransport_symm]
      exact hm z hz
    obtain ⟨v', hv'⟩ := hfix u hu _ hcl ⟨_, hb⟩
    exact ⟨v', fun z hz => hv' _ ⟨z, hz, rfl⟩⟩
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
