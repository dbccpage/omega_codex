import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Geometric
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Characters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable [CurveTheory] {p : ℕ} [Fact p.Prime] {X : Curve p}

theorem exists_isCurve_sup_geometric (Z : X.Cover) [FiniteDimensional X.F Z] :
    ∃ _ : Algebra X.constants ↥(Z ⊔ X.geometric), IsScalarTower X.constants ↥(Z ⊔ X.geometric) X.Ω ∧
      IsCurve X.constants ↥(Z ⊔ X.geometric) := by
  obtain ⟨s, rfl⟩ := (IntermediateField.essFiniteType_iff (K := Z)).1 inferInstance
  rw [sup_comm, ← IntermediateField.restrictScalars_adjoin_eq_sup]
  let E := IntermediateField.adjoin X.geometric (s : Set X.Ω)
  have : FiniteDimensional X.geometric E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h : IsScalarTower X.constants E X.Ω := .of_algebraMap_eq' rfl
  exact ⟨(inferInstance : Algebra X.constants E), h,
    (CurveTheory.places.index X.constants X.geometric E (isCurve_geometric X)).1⟩

theorem finiteDimensional_cohomology (l : ℕ) [Fact l.Prime] (Z : X.Cover) [FiniteDimensional X.F Z] :
    FiniteDimensional ℚ_[l] (X.cohomology l (Z ⊔ X.geometric)) := by
  have h := exists_isCurve_sup_geometric Z
  generalize Z ⊔ X.geometric = W at h ⊢
  obtain ⟨_, _, hW⟩ := h
  obtain ⟨L, π, hL, hcont, hπ, -, hker⟩ := exists_isUnr X.constants W ∅
  have := maximal_unramified_outside_properties.galois _ _ _ _ hL
  obtain ⟨g, r, a, b, c, -, -, htype, -⟩ := SurfaceGroups₃.Geo.type CurveTheory.riemannExistence
    CurveTheory.riemannRoch ⟨card_constants_le X, hW, Set.finite_empty, by simp, hL⟩
  choose s hs using fun i => hπ (Sum.elim a (Sum.elim b c) i)
  refine .of_injective (LinearMap.funLeft ℚ_[l] ℚ_[l] (fun i => (s i).1) ∘ₗ (X.cohomology l W).subtype)
    ((injective_iff_map_eq_zero _).2 ?_)
  rintro ⟨χ, h₁, h₂, h₃, h₄⟩ h0
  have hχ : IsCharacterOn W.fixingSubgroup χ := ⟨h₁, fun h h' => h₃ _ h _ h'⟩
  have hclosed := hχ.isClosed_ker (InfiniteGalois.fixingSubgroup_isClosed W)
  have : CompactSpace W.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed W).isCompact
  let H := hχ.ker.subgroupOf W.fixingSubgroup
  have hgen (i) : Sum.elim a (Sum.elim b c) i ∈ H.map π := ⟨s i, ⟨(s i).2, congrFun h0 i⟩, hs i⟩
  have htop := SurfaceGroups₃.eq_top htype (H.map π)
    ((hclosed.preimage continuous_subtype_val).isCompact.image hcont).isClosed
    (fun i => hgen (.inl i)) (fun i => hgen (.inr (.inl i))) fun i => hgen (.inr (.inr i))
  have hle : unramifiedKernel X.constants W ∅ ≤ hχ.ker :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun σ ⟨hσ, w, hw, _, h⟩ =>
      ⟨hσ, h₄ w σ ((isPlace_comap_constants W).1 hw) h⟩) hclosed
  have hH : H = ⊤ := by
    rw [← Subgroup.comap_map_eq_self (f := π) (H := H) fun σ h => hle ((hker σ).1 h), htop,
      Subgroup.comap_top]
  ext σ
  by_cases hσ : σ ∈ W.fixingSubgroup
  exacts [(Subgroup.subgroupOf_eq_top.1 hH hσ).2, h₂ σ hσ]

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
