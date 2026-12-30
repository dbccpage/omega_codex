import Gln.AlgebraicGeometry.Flattening.Chow.QuasiProjectiveImage
import Gln.AlgebraicGeometry.Flattening.Graph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Chow

lemma cover_of {S X U : Scheme.{u}} (f : X ⟶ S) {n : ℕ} (γ : U ⟶ projSpace n X)
    [IsDominant (γ ≫ projSpace.over n X)]
    (h : IsHQuasiProjective ((γ.imageι ≫ projSpace.over n X) ≫ f)) :
    IsChowCover f (γ.imageι ≫ projSpace.over n X) := by
  refine ⟨⟨n, γ.imageι, inferInstance, rfl⟩, inferInstance, ?_, h, fun _ => ?_⟩
  · have : IsDominant (γ.toImage ≫ γ.imageι ≫ projSpace.over n X) := by
      rwa [← Category.assoc, γ.toImage_imageι]
    have : IsDominant (γ.imageι ≫ projSpace.over n X) := .of_comp γ.toImage _
    exact surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range
  · obtain ⟨m, i, hi, e⟩ := h
    have : IsProper (i ≫ projSpace.over m S) := by rw [e]; infer_instance
    have : IsProper i := .of_comp i (projSpace.over m S)
    exact ⟨m, i, IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range, e⟩

lemma modif {X P : Scheme.{u}} (U : X.Opens) (hU : Dense (U : Set X)) [QuasiCompact U.ι]
    (p : P ⟶ X) [IsSeparated p] (γ : U.toScheme ⟶ P) (h : γ ≫ p = U.ι) :
    IsModification (γ.imageι ≫ p) := by
  have : QuasiCompact (γ ≫ p) := by rwa [h]
  have : QuasiCompact γ := .of_comp γ p
  have : IsImmersion (γ ≫ p) := by rw [h]; infer_instance
  have : IsImmersion γ := .of_comp γ p
  have := AffineBlowup₂.dom γ
  have h1 : γ.toImage ≫ γ.imageι ≫ p = U.ι := by rw [← Category.assoc, γ.toImage_imageι, h]
  have h2 : ∀ y, γ.toImage y ∈ (γ.imageι ≫ p) ⁻¹ᵁ U := fun y => by
    change (γ.toImage ≫ γ.imageι ≫ p) y ∈ U
    rw [h1]
    exact y.2
  have hd : DenseRange γ.toImage := γ.toImage.denseRange
  have hr : IsReduced X → IsReduced γ.image := fun _ =>
    IsSchemeTheoreticallyDominant.isReduced γ.toImage
  have hi : IrreducibleSpace X → IrreducibleSpace γ.image := fun _ => by
    have : Nonempty U.toScheme := hU.nonempty.to_subtype
    have : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
    have h3 := ((IrreducibleSpace.isIrreducible_univ U.toScheme).image γ.toImage
      γ.toImage.continuous.continuousOn).closure
    rw [Set.image_univ, hd.closure_range] at h3
    exact (irreducibleSpace_def _).2 h3
  refine ⟨⟨U, hU, hd.mono (by rintro _ ⟨y, rfl⟩; exact h2 y), ?_⟩, hr, hi, fun _ => ?_⟩
  · obtain ⟨l, hl⟩ := to_open γ.toImage _ h2
    have : IsOpenImmersion (l ≫ Scheme.Opens.ι _) := by rw [hl]; infer_instance
    have : IsOpenImmersion l := .of_comp l (Scheme.Opens.ι _)
    have : Surjective l := ⟨fun z => by
      obtain ⟨y, hy⟩ := Graph.mem_range' γ p U.ι h z.1 ⟨⟨_, z.2⟩, rfl⟩
      exact ⟨y, Subtype.ext (by rw [← hy, ← hl]; rfl)⟩⟩
    have : IsIso l := (isIso_iff_isOpenImmersion_and_surjective l).2 ⟨‹_›, ‹_›⟩
    have : IsIso (l ≫ (γ.imageι ≫ p) ∣_ U) := by
      have e : l ≫ (γ.imageι ≫ p) ∣_ U = 𝟙 _ := by
        rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hl, h1,
          Category.id_comp]
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_left l _
  · have := hr inferInstance
    have := hi inferInstance
    exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma dense_open {X : Scheme.{u}} (hX : (irreducibleComponents X).Finite) {ι : Type u} [Finite ι]
    (W : ι → X.Opens) : ∃ U : X.Opens, IsCompact (U : Set X) ∧ Dense (U : Set X) ∧
      ∀ i, IsClosed ((U.ι ⁻¹ᵁ W i : U.toScheme.Opens) : Set U.toScheme) := by
  let A : ι → Set X := fun i => W i ∪ (closure (W i))ᶜ
  have hA : ∀ i, IsOpen (A i) := fun i => (W i).2.union isClosed_closure.isOpen_compl
  have hd : Dense (⋂ i, A i) := (Set.finite_range A).dense_sInter
    (by rintro _ ⟨i, rfl⟩; exact hA i) (by
      rintro _ ⟨i, rfl⟩ p
      by_cases hp : p ∈ closure (W i : Set X)
      · exact closure_mono Set.subset_union_left hp
      · exact subset_closure (Or.inr hp))
  have h0 : ∀ Z : irreducibleComponents X, ∃ B : X.Opens, IsCompact (B : Set X) ∧
      (B : Set X) ⊆ ⋂ i, A i ∧ ((Z.1 ∩ ⋂ i, A i).Nonempty → (Z.1 ∩ B).Nonempty) := by
    intro Z
    by_cases h : (Z.1 ∩ ⋂ i, A i).Nonempty
    · obtain ⟨p, h1, h2⟩ := h
      obtain ⟨_, ⟨B, hB, rfl⟩, h3, h4⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open h2
        (isOpen_iInter_of_finite hA)
      exact ⟨B, hB.isCompact, h4, fun _ => ⟨p, h1, h3⟩⟩
    · exact ⟨⊥, isCompact_empty, Set.empty_subset _, fun h' => (h h').elim⟩
  choose B h1 h2 h3 using h0
  have := hX.to_subtype
  refine ⟨⨆ Z, B Z, ?_, ?_, fun i => ?_⟩
  · rw [Opens.coe_iSup]
    exact isCompact_iUnion h1
  · refine dense_closure.1 (hd.mono fun p hp => ?_)
    let Z : irreducibleComponents X := ⟨_, irreducibleComponent_mem_irreducibleComponents p⟩
    exact closure_mono (Set.inter_subset_right.trans (le_iSup B Z))
      (subset_closure_inter_of_isPreirreducible_of_isOpen Z.2.1.2 (B Z).2
        (h3 Z ⟨p, mem_irreducibleComponent, hp⟩) mem_irreducibleComponent)
  · convert (isClosed_closure (s := (W i : Set X))).preimage (⨆ Z, B Z).ι.continuous using 1
    refine Set.ext fun p => ⟨fun h => subset_closure h, fun h => ?_⟩
    obtain ⟨Z, hZ⟩ := Opens.mem_iSup.1 p.2
    exact (Set.mem_iInter.1 (h2 Z hZ) i).resolve_right fun h' => h' h

end FlatteningTheory.Chow
