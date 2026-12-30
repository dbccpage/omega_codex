import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.StabiliserImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.SingleClassCrossedMaps

namespace AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k k' : ℕ}

theorem exists_equivariant_edge_function_extension (c : Fin k → F) (c' : Fin k' → F) (ε : Fin k' → Fin k) (hε : Function.Injective ε)
    (hcc : ∀ s, ConjCyc (c (ε s)) (c' s)) :
    ∃ (η : C(procyclicCosetSpace c', procyclicCosetSpace c)) (X : locallyConstantModP p (procyclicCosetSpace c') →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c)),
      (∀ (z : F) e, η (z • e) = z • η e) ∧ (∀ f e, X f (η e) = f e) ∧
      ∀ (z : F) f, X (LocallyConstant.comap (smulContinuousMap z) f) = LocallyConstant.comap (smulContinuousMap z) (X f) := by
  choose γ hγ using hcc
  have h1 : ∀ s, ∀ z ∈ Cyc (c' s), (γ s)⁻¹ * MonoidHom.id F z * γ s ∈ Cyc (c (ε s)) := by
    intro s z hz
    rw [← mem_cyc_conj_iff₂, ← hγ s]
    exact hz
  have h2 : ∀ s, ∀ z ∈ Cyc (c (ε s)), (γ s)⁻¹⁻¹ * MonoidHom.id F z * (γ s)⁻¹ ∈ Cyc (c' s) := by
    intro s z hz
    rw [hγ s, inv_inv]
    exact conj_mem_cyc_conj₅ _ hz
  let B : ∀ s, C(F ⧸ Cyc (c (ε s)), procyclicCosetSpace c') := fun s =>
    ⟨fun q => ⟨s, cyclicCosetMap (MonoidHom.id F) (c (ε s)) (c' s) (γ s)⁻¹ (h2 s) q⟩,
      continuous_sigmaMk.comp (cyclicCosetMap_cont _ continuous_id _ _ _ _)⟩
  have hB : ∀ s (x : F), B s (QuotientGroup.mk x) = ⟨s, QuotientGroup.mk (x * (γ s)⁻¹)⟩ := fun _ _ => rfl
  let X : locallyConstantModP p (procyclicCosetSpace c') →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) :=
    ∑ s, (edgeZeroExtensionLinear p c (ε s)).comp (LocallyConstant.comapₗ (ZMod p) (B s))
  have hX : ∀ f e, X f e = ∑ s, edgeZeroExtensionFun p c (ε s) (fun q => f (B s q)) e := by
    intro f e
    simp only [X, LinearMap.sum_apply]
    rw [locallyConstant_zmod_sum_apply]
    rfl
  refine ⟨⟨classSpaceMap c' c (MonoidHom.id F) ε γ h1, classSpaceMap_cont c' c _ continuous_id _ _ h1⟩, X,
    classSpaceMap_smul c' c _ ε γ h1, ?_, ?_⟩
  · rintro f ⟨s, q⟩
    induction q using QuotientGroup.induction_on with
    | H x =>
      show X f ⟨ε s, QuotientGroup.mk (x * γ s)⟩ = _
      rw [hX, Finset.sum_eq_single s]
      · rw [extF_self, hB, mul_inv_cancel_right]
      · intro s' _ hs
        exact edgeZeroExtensionFun_of_ne p c _ _ (fun h => hs (hε h).symm) _ _
      · intro h; exact absurd (Finset.mem_univ s) h
  · intro z f
    ext ⟨j, q⟩
    induction q using QuotientGroup.induction_on with
    | H x =>
      show X _ _ = X f ⟨j, QuotientGroup.mk (z * x)⟩
      rw [hX, hX]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : j = ε s
      · subst h
        rw [extF_self, extF_self, hB, hB, mul_assoc]
        rfl
      · rw [edgeZeroExtensionFun_of_ne p c _ _ h, edgeZeroExtensionFun_of_ne p c _ _ h]

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_vertex_fixed_by_stabilizer {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (c : Fin k → F)
    (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V) (c' : Fin k' → F)
    (V' : Type) [TopologicalSpace V'] [CompactSpace V'] [T2Space V'] [TotallyDisconnectedSpace V']
    [MulAction F V'] [ContinuousSMul F V'] (o' t' : procyclicCosetSpace c' → V') (ε : Fin k' → Fin k)
    (hε : Function.Injective ε) (hP : ProP p F) (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t)
    (hM : ∀ s, MaxCyc (c s)) (hN : NoPartIsCoboundary p c o t) (hT' : isProfiniteTreeModP p c' V' o' t')
    (hcc : ∀ s, ConjCyc (c (ε s)) (c' s)) (v0 : V') (v : V) :
    ∃ v' : V', ∀ z ∈ stabilizer F v, z • v' = v' := by
  obtain ⟨η, X, hη, hX, hXs⟩ := exists_equivariant_edge_function_extension p c c' ε hε hcc
  obtain ⟨⟨u, hu, huc⟩, hfix⟩ := Top.coboundaryFixesVertex_holds₂ p F k' c' V' o' t' hP hT' v0
  have hcr : isCrossedMeasureMap p (fun z => (u z).comp (LocallyConstant.comapₗ (ZMod p) η)) := by
    refine ⟨fun x y => ?_, fun f => huc.2 (LocallyConstant.comap η f)⟩
    beta_reduce
    rw [huc.1, LinearMap.add_comp]
    congr 1
    ext f
    show u y _ = u y _
    congr 1
    ext e
    show f (η (x • e)) = f (x • η e)
    rw [hη]
  obtain ⟨m, hm⟩ := Top.coboundaryOnStabilisers_holds p F g a b k c V o t hP hS hT hM hN _ hcr v
  have hcl : IsClosed ((stabilizer F v : Subgroup F) : Set F) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  refine hfix u hu _ hcl ⟨m.comp X, fun z hz => ?_⟩
  ext f
  have h3 := DFunLike.congr_fun (hm z hz) (X f)
  have h4 : LocallyConstant.comap η (X f) = f := by
    ext e
    exact hX f e
  change u z (LocallyConstant.comap η (X f)) = m (X f) - m (LocallyConstant.comap (smulContinuousMap z) (X f)) at h3
  rw [h4, ← hXs] at h3
  exact h3
end
end AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
