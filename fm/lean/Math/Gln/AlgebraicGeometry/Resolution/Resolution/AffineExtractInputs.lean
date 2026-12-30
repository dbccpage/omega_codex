import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartInputs
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartIsolationStep
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartAliveTopology
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

private theorem subset_or_subset_of_isIrreducible {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem exists_mem_finset_subset_of_isIrreducible {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (hcl : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert hcl hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ hsub'
    obtain ⟨x, hx⟩ := hs.1
    have hx' := hsub' hx
    simp at hx'
  · intro a G _ ih hcl' hsub'
    have hcla : IsClosed a := hcl' a (Finset.mem_insert_self a G)
    have hclG : ∀ Z ∈ G, IsClosed Z := fun Z hZ => hcl' Z (Finset.mem_insert_of_mem hZ)
    have hclU : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z hZ => hclG Z hZ)
    have hsub2 : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := hsub' hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases subset_or_subset_of_isIrreducible hs hcla hclU hsub2 with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, hZ, hZs⟩ := ih hclG hh
      exact ⟨Z, Finset.mem_insert_of_mem hZ, hZs⟩

theorem exists_mem_of_isIrreducible_subset_sUnion {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (hcl : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, hZ, hsZ⟩ :=
    exists_mem_finset_subset_of_isIrreducible hs hF.toFinset
      (fun Z hZ => hcl Z (hF.mem_toFinset.mp hZ))
      (by
        intro y hy
        obtain ⟨Z, hZF, hyZ⟩ := hsub hy
        refine ⟨Z, ?_, hyZ⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using hZF)
  exact ⟨Z, hF.mem_toFinset.mp hZ, hsZ⟩

private theorem exists_isOpen_preimage_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem isPreirreducible_preimage_of_isClosedEmbedding {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (hran : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu hv hsu hsv
  obtain ⟨U, hU, hUeq⟩ := exists_isOpen_preimage_eq hf hu
  obtain ⟨V, hV, hVeq⟩ := exists_isOpen_preimage_eq hf hv
  obtain ⟨x, hxt, hxu⟩ := hsu
  obtain ⟨y, hyt, hyv⟩ := hsv
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [hUeq]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [hVeq]; exact hyv
    exact hy'
  obtain ⟨z, hzt, hzU, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, hyt, hyV⟩
  obtain ⟨w, rfl⟩ := hran hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := hzU
    rw [hUeq] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [hVeq] at hw
    exact hw

theorem isIrreducible_preimage_of_isClosedEmbedding {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (hran : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, isPreirreducible_preimage_of_isClosedEmbedding hf hran ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := hran hz
  exact ⟨w, hz⟩

theorem frozenComponents_subset_irreducibleComponents (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenComponents i ⊆
      irreducibleComponents ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17 i) := by
  intro C hC
  exact (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).mem_frozenComponents i C).mp hC).1

theorem isClosedEmbedding_frozenι (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenIdeal i).subschemeι

theorem range_frozenι_eq_sUnion_frozenComponents (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len) :
    Set.range ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base =
      ⋃₀ ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenComponents i) := by
  have hNoeth : TopologicalSpace.NoetherianSpace
      ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17 i) :=
    ChartSetup.isolationField2 ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A)
      (Isolation.isNoetherian_level_toChartSetup (affineSpaceChart hemb hsnc hsm k Y pY) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base =
      (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenIdeal i).support :
        Set ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenIdeal i)
  rw [h1, ExtractSetup.frozenIdeal_eq, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    ExtractSetup.frozenClosed_coe, ExtractSetup.frozenLocus_eq]

theorem resolution_lemma1 (A : PrincAlg.{u}) (hA : IsPrincAlg A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) :
    ResolutionDef1 A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  show (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef11
      (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len = ⊤
  have htop : (Isolation.chartPrincSeq k Y pY (affineSpaceChart hemb hsnc hsm k Y pY) A).ideal
      ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A).len = ⊤ := by
    have h := hA.final_eq_top k (affineSpaceChart hemb hsnc hsm k Y pY).ambient
      (affineSpaceChart hemb hsnc hsm k Y pY).ambientStruct
      (AlgebraicGeometry.Scheme.Hom.ker (affineSpaceChart hemb hsnc hsm k Y pY).emb)
      (affineSpaceChart hemb hsnc hsm k Y pY).nonzeroOnComponents_ker
      ([] : List (affineSpaceChart hemb hsnc hsm k Y pY).ambient.IdealSheafData)
      (affineSpaceChart hemb hsnc hsm k Y pY).sncEmpty
    rw [MarkedSeq.finalIdeal_eq] at h
    exact h
  have hno : ∀ C : Set ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17
        (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len),
      C ∉ irreducibleComponents ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17
        (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have himgCl : IsClosed (⇑(((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A).resolutionDef21
        ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A).len).base '' C) :=
      (ChartSetup.isolationField1
        ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, hord⟩ := Isolation.isolationClaim_of_le (affineSpaceChart hemb hsnc hsm k Y pY) A
      ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A).len le_rfl C hC ξ hξ himgCl
    rw [htop] at hord
    have h01 : (0 : ℕ∞) = 1 := (orderAt_top _).symm.trans hord
    simp at h01
  have : IsEmpty ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17
      (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef11
      (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len).support :
      Set ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level
        (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).mpr hsupp

theorem affineFrozenOffBoundary (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) :
    AffineFrozenOffBoundary A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _ i hi j hj C hC hsubset
  have hle : i ≤ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len := le_of_lt hi
  have hNoeth : TopologicalSpace.NoetherianSpace
      ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17 i) :=
    ChartSetup.isolationField2 ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A)
      (Isolation.isNoetherian_level_toChartSetup (affineSpaceChart hemb hsnc hsm k Y pY) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base :=
    isClosedEmbedding_frozenι A hemb hsnc hsm k Y pY i
  have hrange : Set.range ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base =
      ⋃₀ ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenComponents i) :=
    range_frozenι_eq_sUnion_frozenComponents A hemb hsnc hsm k Y pY i hi
  have hsubIC : (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenComponents i ⊆
      irreducibleComponents ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17 i) :=
    frozenComponents_subset_irreducibleComponents A hemb hsnc hsm k Y pY i
  have hfin : ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenComponents i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset hsubIC
  have hCirr : IsIrreducible C := hC.1
  have himgIrr :
      IsIrreducible (⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base '' C) :=
    hCirr.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, hC₀mem, hC₀sub⟩ :=
    exists_mem_of_isIrreducible_subset_sUnion himgIrr hfin
      (fun Z hZ => isClosed_of_mem_irreducibleComponents _ (hsubIC hZ))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have hC₀ic : C₀ ∈ irreducibleComponents
      ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef17 i) := hsubIC hC₀mem
  have hC₀range :
      C₀ ⊆ Set.range ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem hC₀mem
  have hpre : IsIrreducible
      (⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base ⁻¹' C₀) :=
    isIrreducible_preimage_of_isClosedEmbedding hfemb hC₀range hC₀ic.1
  have hCsub : C ⊆ ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base ⁻¹' C₀ :=
    fun z hz => hC₀sub ⟨z, hz, rfl⟩
  have hCeq : ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre hCsub
  have himg : ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base '' C = C₀ := by
    refine Set.Subset.antisymm hC₀sub ?_
    intro z hz
    obtain ⟨w, rfl⟩ := hC₀range hz
    exact ⟨w, hCeq hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC₀ic.1 (isClosed_of_mem_irreducibleComponents _ hC₀ic)
  have hξmem : ξ ∈ ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base '' C := by
    rw [himg]
    exact hξ.mem
  obtain ⟨w, hwC, hw⟩ := hξmem
  have hmem : ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base ξ ∈
      ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i ≫
        (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base '' C := by
    refine ⟨w, hwC, ?_⟩
    show ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base
        (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base w) =
      ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base ξ
    rw [hw]
  have hx := hsubset hmem
  have hclear := ChartSetup.clear_aliveι_of_isGenericPoint
    ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A)
    (Isolation.isNoetherian_level_toChartSetup (affineSpaceChart hemb hsnc hsm k Y pY) A) i hle
    C₀ hC₀ic ξ hξ
  exact Isolation.not_clear_of_mem_boundary_support (affineSpaceChart hemb hsnc hsm k Y pY) A i hle
    (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).boundary i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx hclear

end Hironaka

end
