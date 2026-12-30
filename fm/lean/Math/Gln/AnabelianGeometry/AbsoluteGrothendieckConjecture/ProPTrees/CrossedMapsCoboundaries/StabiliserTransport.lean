import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.InducedEdgeMap

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem move_main : TransportStatement p := by
  intro hC hF F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hN φ hφ hcc v
  choose γ hγ using hcc
  have hφ1 : Continuous φ.toMonoidHom := hφ
  have hφe : Continuous φ.toEquiv := hφ
  have hφs : Continuous φ.symm.toMonoidHom := hφe.continuous_symm_of_equiv_compact_to_t2
  have h1 : ∀ s, ∀ z ∈ Cyc (c s), (γ s)⁻¹ * φ.toMonoidHom z * γ s ∈ Cyc (c s) := by
    intro s z hz
    rw [← mem_cyc_conj_iff₂, ← hγ s]
    exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem φ.toMonoidHom hφ1 hz
  have h2 : ∀ s, ∀ z ∈ Cyc (c s),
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
  let η : procyclicCosetSpace c ≃ₜ procyclicCosetSpace c :=
    { toFun := edgeMapOfHom c φ.toMonoidHom γ h1
      invFun := edgeMapOfHom c φ.symm.toMonoidHom (fun s => φ.symm (γ s)⁻¹) h2
      left_inv := edgeMapOfHom_edgeMapOfHom c _ _ (fun x => φ.symm_apply_apply x) _ _ (fun s => by simp) h1 h2
      right_inv := edgeMapOfHom_edgeMapOfHom c _ _ (fun x => φ.apply_symm_apply x) _ _ (fun s => by simp) h2 h1
      continuous_toFun := edgeMapOfHom_cont c _ hφ1 _ h1
      continuous_invFun := edgeMapOfHom_cont c _ hφs _ h2 }
  have hη : ∀ (z : F) e, η (z • e) = φ z • η e := edgeMapOfHom_smul c _ γ h1
  obtain ⟨⟨u, hu, huc⟩, hfix⟩ := hF F k c V o t hP hT v
  have hcr : isCrossedMeasureMap p (fun z => measureTransport p η (u (φ z))) := by
    refine ⟨fun x y => ?_, fun f => ?_⟩
    · show measureTransport p η (u (φ (x * y))) = _
      rw [map_mul, huc.1, measureTransport_add, measureTransport_measureTranslate p η φ hη]
    · exact (huc.2 (homeomorphPullback₂ p η.symm f)).comp_continuous hφ
  obtain ⟨m, hm⟩ := hC F g a b k c V o t hP hS hT hM hN _ hcr v
  have hcl : IsClosed (((stabilizer F v).map φ.toMonoidHom : Subgroup F) : Set F) := by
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
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
