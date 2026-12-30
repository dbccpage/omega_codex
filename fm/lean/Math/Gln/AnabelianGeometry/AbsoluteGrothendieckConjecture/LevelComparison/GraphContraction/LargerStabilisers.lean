import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.StabiliserImages

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
  (η : X → Y) (hc : Continuous η) (hi : Function.Injective η) (ho : IsOpen (Set.range η))

def locallyConstantExtendZero : locallyConstantModP p X →ₗ[ZMod p] locallyConstantModP p Y where
  toFun f := ⟨Function.extend η f 0, fun s => by
    have hop : IsOpenMap η := (Topology.IsOpenEmbedding.mk (hc.isClosedEmbedding hi).isEmbedding ho).isOpenMap
    have e : Function.extend η f 0 ⁻¹' s = η '' (f ⁻¹' s) ∪ ((Set.range η)ᶜ ∩ {_y | (0 : ZMod p) ∈ s}) := by
      ext y
      by_cases h : ∃ a, η a = y
      · obtain ⟨a, rfl⟩ := h
        simp [hi.extend_apply, hi.eq_iff]
      · have h' : ∀ a, η a ≠ y := fun a e => h ⟨a, e⟩
        simp [h']
    rw [e]
    exact (hop _ (f.isLocallyConstant s)).union
      ((isCompact_range hc).isClosed.isOpen_compl.inter isOpen_const)⟩
  map_add' f f' := by
    ext y
    show Function.extend η (f + f') 0 y = Function.extend η f 0 y + Function.extend η f' 0 y
    by_cases h : ∃ a, η a = y
    · obtain ⟨a, rfl⟩ := h
      simp [hi.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' s f := by
    ext y
    show Function.extend η (s • f) 0 y = s • Function.extend η f 0 y
    by_cases h : ∃ a, η a = y
    · obtain ⟨a, rfl⟩ := h
      simp [hi.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

theorem locallyConstantExtendZero_apply (f : locallyConstantModP p X) (y : Y) : locallyConstantExtendZero p η hc hi ho f y = Function.extend η f 0 y := rfl
end

theorem exists_vertex_fixed_by_stabilizer₂ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
    {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V} {k' : ℕ} {c' : Fin k' → F}
    {V' : Type} [TopologicalSpace V'] [CompactSpace V'] [T2Space V'] [TotallyDisconnectedSpace V']
    [MulAction F V'] [ContinuousSMul F V'] {o' t' : procyclicCosetSpace c' → V'} (ε : Fin k' → Fin k) (hε : Function.Injective ε)
    (hP : ProP p F) (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t) (hM : ∀ s : Fin k, MaxCyc (c s))
    (hN : NoPartIsCoboundary p c o t) (hT' : isProfiniteTreeModP p c' V' o' t') (hcc : ∀ s : Fin k', ConjCyc (c (ε s)) (c' s)) (v0 : V')
    (v : V) : ∃ v' : V', ∀ z ∈ stabilizer F v, z • v' = v' := by
  choose γ hγ using hcc
  have h1 : ∀ s z, z ∈ Cyc (c' s) ↔ (γ s)⁻¹ * MonoidHom.id F z * γ s ∈ Cyc (c (ε s)) := by
    intro s z
    rw [← mem_cyc_conj_iff₂, ← hγ s]
    rfl
  let η : procyclicCosetSpace c' → procyclicCosetSpace c := classSpaceMap c' c (MonoidHom.id F) ε γ fun s z hz => (h1 s z).1 hz
  have hη : ∀ (z : F) e, η (z • e) = z • η e := classSpaceMap_smul c' c _ ε γ _
  have hc : Continuous η := classSpaceMap_cont c' c _ continuous_id _ _ _
  have hi : Function.Injective η := by
    rintro ⟨s, q⟩ ⟨s', q'⟩ h
    obtain rfl : s = s' := hε (congrArg Sigma.fst h)
    induction q using QuotientGroup.induction_on with | _ x => ?_
    induction q' using QuotientGroup.induction_on with | _ x' => ?_
    have h2 : (⟨ε s, QuotientGroup.mk (x * γ s)⟩ : procyclicCosetSpace c) = ⟨ε s, QuotientGroup.mk (x' * γ s)⟩ := h
    have h3 := QuotientGroup.eq.1 (sigma_mk_injective (β := fun i => F ⧸ Cyc (c i)) h2)
    have h4 : (x : F ⧸ Cyc (c' s)) = x' := QuotientGroup.eq.2 ((h1 s _).2 (by simpa [mul_assoc] using h3))
    rw [h4]
  have ho : IsOpen (Set.range η) := by
    have e : Set.range η = Sigma.fst ⁻¹' Set.range ε := by
      ext ⟨s, q⟩
      constructor
      · rintro ⟨⟨s', q'⟩, h⟩
        exact ⟨s', congrArg Sigma.fst h⟩
      · rintro ⟨s', rfl : ε s' = s⟩
        induction q using QuotientGroup.induction_on with | _ x => ?_
        refine ⟨⟨s', QuotientGroup.mk (x * (γ s')⁻¹)⟩, ?_⟩
        show (⟨ε s', QuotientGroup.mk (x * (γ s')⁻¹ * γ s')⟩ : procyclicCosetSpace c) = _
        rw [inv_mul_cancel_right]
    rw [e]
    exact (isOpen_discrete _).preimage (continuous_sigma fun _ => continuous_const)
  have := InvariantBilinearForms.bi_t2E c
  have := InvariantBilinearForms.bi_cpE c'
  let L : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c') := LocallyConstant.comapₗ (ZMod p) ⟨η, hc⟩
  let S := locallyConstantExtendZero p η hc hi ho
  have hLS : ∀ f, L (S f) = f := fun f => by
    ext e
    exact hi.extend_apply f 0 e
  have hL : ∀ (z : F) f, L (LocallyConstant.comap (smulContinuousMap z) f) = LocallyConstant.comap (smulContinuousMap z) (L f) :=
    fun z f => by
      ext e
      exact congrArg f (hη z e).symm
  have hSz : ∀ (z : F) f, S (LocallyConstant.comap (smulContinuousMap z) f) = LocallyConstant.comap (smulContinuousMap z) (S f) :=
    fun z f => by
      ext e
      show Function.extend η (LocallyConstant.comap (smulContinuousMap z) f) 0 e = Function.extend η f 0 (z • e)
      by_cases h : ∃ a, η a = e
      · obtain ⟨a, rfl⟩ := h
        rw [← hη, hi.extend_apply, hi.extend_apply]
        rfl
      · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _
          fun ⟨a, ha⟩ => h ⟨z⁻¹ • a, by rw [hη, ha, inv_smul_smul]⟩]
        rfl
  obtain ⟨⟨u, hu, huc⟩, hfix⟩ := Top.coboundaryFixesVertex_holds₂ p F k' c' V' o' t' hP hT' v0
  have hcr : isCrossedMeasureMap p (fun z => (u z).comp L) := by
    refine ⟨fun x y => ?_, fun f => huc.2 (L f)⟩
    ext f
    show u (x * y) (L f) = u x (L f) + u y (L (LocallyConstant.comap (smulContinuousMap x) f))
    rw [huc.1, hL]
    rfl
  obtain ⟨m, hm⟩ := Top.coboundaryOnStabilisers_holds p F g a b k c V o t hP hS hT hM hN _ hcr v
  refine hfix u hu _ (isClosed_eq (continuous_id.smul continuous_const) continuous_const) ⟨m.comp S, fun z hz => ?_⟩
  ext f
  have h5 : u z (L (S f)) = m (S f) - m (LocallyConstant.comap (smulContinuousMap z) (S f)) := LinearMap.congr_fun (hm z hz) (S f)
  rw [hLS, ← hSz] at h5
  exact h5

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd
