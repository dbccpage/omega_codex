import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.ImageGaloisGroup

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Fr

variable {d : ℕ} (P : gaussFieldModel p d) (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

def imageFieldFrame : completeAlgClosedFieldWithAction p where
  Cp := P.Cl.F.Cp
  instNF := P.Cl.F.instNF
  instUltrametric := P.Cl.F.instUltrametric
  instCS := P.Cl.F.instCS
  instAlgClosed₂ := P.Cl.F.instAlgClosed₂
  charZeroInstance := P.Cl.F.charZeroInstance
  G := imageFieldFixer P K
  instGr := inferInstance
  instTopologicalSpace₂ := inferInstance
  instIsTopologicalGroup₂ := inferInstance
  instMulSemiringAction₂ := inferInstance

theorem isClosed_fixingPreimageSubgroup (hK : IsOpen (inertiaFixingSubgroup K : Set (padicInertiaSubgroup p))) :
    IsClosed (imageFieldFixer P K : Set P.Cl.F.G) :=
  (Subgroup.isClosed_of_isOpen _ hK).preimage P.PadicComplexEmbeddingPart.res_cont

theorem compactSpace_fixingPreimageSubgroup (hK : IsOpen (inertiaFixingSubgroup K : Set (padicInertiaSubgroup p))) : CompactSpace (imageFieldFixer P K) := by
  have : CompactSpace P.Cl.F.G := P.Cl.compact
  exact isCompact_iff_compactSpace.1 (isClosed_fixingPreimageSubgroup P K hK).isCompact

theorem range_res_eq_inertiaFixingSubgroup :
    (((P.PadicComplexEmbeddingPart.res.comp (imageFieldFixer P K).subtype).range : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) =
      (inertiaFixingSubgroup K : Set (padicInertiaSubgroup p)) := by
  ext τ
  simp only [SetLike.mem_coe, MonoidHom.mem_range, MonoidHom.coe_comp, Subgroup.coe_subtype,
    Function.comp_apply]
  constructor
  · rintro ⟨σ, rfl⟩
    exact σ.2
  · intro h
    obtain ⟨σ, hσ⟩ := P.PadicComplexEmbeddingPart.res_onto τ
    exact ⟨⟨σ, show P.PadicComplexEmbeddingPart.res σ ∈ inertiaFixingSubgroup K from hσ ▸ h⟩, hσ⟩

theorem isOpen_range_res_imageFieldFixer (hK : IsOpen (inertiaFixingSubgroup K : Set (padicInertiaSubgroup p))) :
    IsOpen (((P.PadicComplexEmbeddingPart.res.comp (imageFieldFixer P K).subtype).range : Subgroup (padicInertiaSubgroup p)) :
      Set (padicInertiaSubgroup p)) := by
  rw [range_res_eq_inertiaFixingSubgroup]
  exact hK

def gaussCoordClosureField : Subfield P.Cl.F.Cp :=
  (Subfield.closure ((imageField P K : Set P.Cl.F.Cp) ∪ Set.range (gaussAffineCoord P))).topologicalClosure

theorem gaussPoint_mem_frameField (j : Fin (d + 1)) : gaussPointHomogeneousCoords P j ∈ gaussCoordClosureField P K := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [gaussPointHomogeneousCoords, Fin.cons_zero]; exact one_mem _
  · refine Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, ?_⟩))
    simp [gaussPointHomogeneousCoords, gaussAffineCoord]

theorem smul_eq_of_mem_frameField (σ : P.Cl.F.G) (hσ : σ ∈ imageFieldFixer P K) (x : P.Cl.F.Cp)
    (hx : x ∈ gaussCoordClosureField P K) : σ • x = x := by
  have hle : gaussCoordClosureField P K ≤ closedFixedSubfield P σ := by
    refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 (Set.union_subset ?_ ?_))
      (closedFixedSubfield_closed P σ)
    · intro y hy
      exact smul_eq_of_mem_imageField P K σ hσ y hy
    · rintro _ ⟨i, rfl⟩
      exact P.Cl.fixH σ _
  exact hle hx

theorem frameField_le_gaussPointClosedField : gaussCoordClosureField P K ≤ gaussPointClosedField P := by
  refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 (Set.union_subset ?_ ?_))
    (Subfield.isClosed_topologicalClosure _)
  · intro y hy
    exact Subfield.le_topologicalClosure _ (Subfield.subset_closure
      (Or.inl (K2_le_C P K hy)))
  · rintro _ ⟨i, rfl⟩
    refine Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i.succ, ?_⟩))
    simp [gaussPointHomogeneousCoords, gaussAffineCoord]

theorem F_le_alg : gaussPointClosedField P ≤ (Subfield.closure ((gaussCoordClosureField P K : Set P.Cl.F.Cp) ∪
    {w | IsAlgebraic (imageField P K) w})).topologicalClosure := by
  refine gaussPointClosedField_le P _ (Subfield.isClosed_topologicalClosure _) ?_ ?_
  · rintro x ⟨z, rfl⟩
    refine mem_topologicalClosure_of_approx P fun ε hε => ?_
    obtain ⟨y, hy, hzy⟩ := completedMaxUnramified_dense z ε hε
    exact ⟨P.PadicComplexEmbeddingPart.io y, Subfield.subset_closure (Or.inr (isAlgebraic_subfield_mono (K_le_K2 P K)
      (isAlgebraic_embeddedBaseField_io P hy))), by rw [← map_sub, P.PadicComplexEmbeddingPart.io_norm]; exact hzy⟩
  · intro j
    exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl (gaussPoint_mem_frameField P K j)))

theorem fix_of_F (σ : P.Cl.F.G) (hσ : ∀ x ∈ gaussPointClosedField P, σ • x = x) : σ ∈ imageFieldFixer P K := by
  rw [mem_fixingPreimageSubgroup_iff]
  intro x _
  apply injective_gaussPoint_io P
  rw [← P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
  exact hσ _ (Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))

end Fr

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
