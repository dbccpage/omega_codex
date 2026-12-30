import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupIsoOffCenter
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Topology
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem nonempty_inter_of_dense_of_mem_irreducibleComponents
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hfin' : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have hCirr : IsIrreducible C := hC.1
  have hFclosed : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin'.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have hnotsub : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have hsub' : C ⊆ ⋃₀ (↑hfin'.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, hCz⟩ := isIrreducible_iff_sUnion_isClosed.mp hCirr hfin'.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (hfin'.mem_toFinset.mp hz).1) hsub'
    have hz' : z ∈ irreducibleComponents X \ {C} := hfin'.mem_toFinset.mp hz
    have hzirr : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 hzirr hCz
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC hCz))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp hnotsub
  have hUsub : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra hyC
    have hne : irreducibleComponent y ≠ C := by
      intro h
      apply hyC
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => hne (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ hFclosed.isOpen_compl hxF
  exact ⟨y, hUsub hyU, hyV⟩

namespace ChartSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

variable (S : ChartSetup k Y pY)

theorem isolationField1 (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.resolutionDef21 i).base := by
  have hrange : Set.range ⇑(S.resolutionDef21 i).base
      = ((S.resolutionDef11 i).support : Set ↥(S.level i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.resolutionDef21 i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.resolutionDef11 i).support.2

theorem isolationField2
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (i : ℕ) (hi : i ≤ S.len) :
    TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i) := by
  have := hN i hi
  exact S.noetherianSpace_aliveScheme i inferInstance

theorem notMem_ambientCenter_support_of_isGenericPoint (i : ℕ) (C : Set ↥(S.resolutionDef17 i))
    (hC : C ∈ irreducibleComponents ↥(S.resolutionDef17 i)) (hfr : C ∉ S.frozenComponents i)
    (η : ↥(S.resolutionDef17 i)) (hη : IsGenericPoint η C) :
    (S.resolutionDef21 i).base η ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := by
  intro hmem
  have hηe : closure ({η} : Set ↥(S.resolutionDef17 i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.resolutionDef21 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.level i))) :=
    IsClosed.preimage (S.resolutionDef21 i).base.hom.continuous ((S.ambientCenter i).support).2
  have hmem' : η ∈ ⇑(S.resolutionDef21 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.level i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.resolutionDef21 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.level i)) := by
    rw [← hηe]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem')
  exact hfr ((S.mem_frozenComponents i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem range_aliveι_succ [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (i : ℕ) (hi : i < S.len) :
    Set.range ⇑(S.resolutionDef21 (i + 1)).base =
      closure (⇑(S.blowdown i).base ⁻¹'
        (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i)))) := by
  have hNi : AlgebraicGeometry.IsNoetherian (S.level (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.level (i + 1)) := inferInstance
  have hqc := S.quasiCompact_strictTransformMorphism_alive i hns
  have h1 : Set.range ⇑(S.resolutionDef21 (i + 1)).base
      = ((S.resolutionDef11 (i + 1)).support : Set ↥(S.level (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact support_strictTransform (S.blowdown i) (S.ambientCenter i) (S.resolutionDef11 i)

abbrev offCenterOpen (i : ℕ) : (S.level i).Opens := (S.ambientCenter i).support.compl

@[simp] theorem mem_offCenterOpen (i : ℕ) (x : ↥(S.level i)) :
    x ∈ S.offCenterOpen i ↔ x ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := Iff.rfl

theorem isIso_blowdown_restrict_offCenterOpen (i : ℕ) (hi : i < S.len) :
    CategoryTheory.IsIso (S.blowdown i ∣_ S.offCenterOpen i) := by
  have h : IsBlowup (S.blowdown i) (S.ambientCenter i) :=
    S.ambientSeq.isBlowup_blowupMap i hi
  have h1 := h.restrict (S.ambientCenter i).support.compl
  rw [comap_ι_support_compl_eq_top (S.ambientCenter i)] at h1
  exact h1.isIso_top

def resolutionDef15 (i : ℕ) : (S.resolutionDef17 i).Opens :=
  (TopologicalSpace.Opens.map (S.resolutionDef21 i).base).obj (S.offCenterOpen i)

@[simp] theorem mem_aliveOffCenter (i : ℕ) (x : ↥(S.resolutionDef17 i)) :
    x ∈ S.resolutionDef15 i ↔
      (S.resolutionDef21 i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := Iff.rfl

theorem exists_specializes_aliveMap_eq [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (i : ℕ) (hi : i < S.len)
    (x : ↥(S.resolutionDef17 (i + 1)))
    (hx : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base x) ∉
      ((S.ambientCenter i).support : Set ↥(S.level i)))
    (ξ : ↥(S.resolutionDef17 i)) (hξ : ξ ⤳ (S.resolutionDef14 i).base x) :
    ∃ z : ↥(S.resolutionDef17 (i + 1)), z ⤳ x ∧ (S.resolutionDef14 i).base z = ξ := by
  classical
  have hisoG : CategoryTheory.IsIso (S.blowdown i ∣_ S.offCenterOpen i) :=
    S.isIso_blowdown_restrict_offCenterOpen i hi
  have hcont0 : Continuous ⇑(S.resolutionDef21 i).base := (S.resolutionDef21 i).base.hom.continuous
  have hcontι' : Continuous ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base :=
    (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base.hom.continuous
  have hcontginv : Continuous ⇑(CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base :=
    (CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.resolutionDef17 (i + 1)),
      (S.resolutionDef21 i).base ((S.resolutionDef14 i).base w)
        = (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base w) := by
    intro w
    have h2 : (S.resolutionDef14 i ≫ S.resolutionDef21 i).base w
        = (S.resolutionDef21 (i + 1) ≫ S.blowdown i).base w := by
      rw [S.aliveMap_comp i]
    exact h2
  have hrange0 : Set.range ⇑(S.resolutionDef21 i).base
      = ((S.resolutionDef11 i).support : Set ↥(S.level i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have hrange1 : Set.range ⇑(S.resolutionDef21 (i + 1)).base
      = closure (⇑(S.blowdown i).base ⁻¹'
        (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i)))) :=
    S.range_aliveι_succ hN i hi
  have hemb1 : Topology.IsClosedEmbedding ⇑(S.resolutionDef21 (i + 1)).base :=
    S.isolationField1 (i + 1)
  have hemb0 : Topology.IsClosedEmbedding ⇑(S.resolutionDef21 i).base := S.isolationField1 i
  have hrU : Set.range ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base
      = ((S.offCenterOpen i : (S.level i).Opens) : Set ↥(S.level i)) := by
    rw [Scheme.Opens.range_ι]
  have hrU' : Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base
      = ((S.blowdown i ⁻¹ᵁ S.offCenterOpen i : (S.level (i + 1)).Opens) :
          Set ↥(S.level (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have hιinj : Function.Injective ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base :=
    (Scheme.Opens.ι (S.offCenterOpen i)).isEmbedding.injective
  have hιopen : IsOpenMap ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base := by
    refine (Scheme.Opens.ι (S.offCenterOpen i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [hrU]
    exact (S.offCenterOpen i).2
  have hgcomm : ∀ w : ↥((S.blowdown i ⁻¹ᵁ S.offCenterOpen i).toScheme),
      (Scheme.Opens.ι (S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base w)
        = (S.blowdown i).base
          ((Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base w) := by
    intro w
    have h2 : ((S.blowdown i ∣_ S.offCenterOpen i) ≫
          Scheme.Opens.ι (S.offCenterOpen i)).base w
        = (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i) ≫ S.blowdown i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have hggi : ∀ y : ↥((S.offCenterOpen i).toScheme),
      (S.blowdown i ∣_ S.offCenterOpen i).base
          ((CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i) ≫
        (S.blowdown i ∣_ S.offCenterOpen i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have hgig : ∀ w : ↥((S.blowdown i ⁻¹ᵁ S.offCenterOpen i).toScheme),
      (CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base w) = w := by
    intro w
    have h2 : ((S.blowdown i ∣_ S.offCenterOpen i) ≫
        CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.level i),
      c ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) →
      ∃ c' : ↥(S.level (i + 1)), (S.blowdown i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base := by
      rw [hrU]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base
      ((CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base y), ?_⟩
    rw [← hgcomm, hggi, hy]
  have hK2 : ∀ c' e' : ↥(S.level (i + 1)),
      (S.blowdown i).base c' ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) →
      (S.blowdown i).base e' ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) →
      (S.blowdown i).base e'
          ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.level i)) →
      e' ∈ closure ({c'} : Set ↥(S.level (i + 1))) := by
    intro c' e' hc' he' hsp
    have hc'' : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base := by
      rw [hrU']
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base := by
      rw [hrU']
      exact he'
    obtain ⟨w₁, hw₁⟩ := hc''
    obtain ⟨w₂, hw₂⟩ := he''
    have hsp2 : (Scheme.Opens.ι (S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base w₁)} : Set ↥(S.level i)) := by
      rw [hgcomm w₂, hgcomm w₁, hw₁, hw₂]
      exact hsp
    have hsp3 := IsOpenMap.mem_closure_singleton_of_apply hιopen hιinj hsp2
    have hsp4 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp3).map hcontginv)
    rw [hgig w₂, hgig w₁] at hsp4
    have hsp5 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp4).map hcontι')
    rw [hw₁, hw₂] at hsp5
    exact hsp5
  have hxcl : (S.resolutionDef14 i).base x ∈ closure ({ξ} : Set ↥(S.resolutionDef17 i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base x)
      ∈ closure ({(S.resolutionDef21 i).base ξ} : Set ↥(S.level i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hxcl).map hcont0)
  have hξZ : (S.resolutionDef21 i).base ξ ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := by
    obtain ⟨t, htc, hts⟩ := (mem_closure_iff.mp h1)
      (((S.ambientCenter i).support : Set ↥(S.level i))ᶜ)
      ((S.ambientCenter i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at hts
    rwa [hts] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.resolutionDef21 i).base ξ) hξZ
  have hc'W : c' ∈ ⇑(S.blowdown i).base ⁻¹'
      (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
        ((S.ambientCenter i).support : Set ↥(S.level i))) := by
    have h5 : (S.blowdown i).base c' ∈ (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
        ((S.ambientCenter i).support : Set ↥(S.level i))) := by
      rw [hc']
      refine ⟨?_, hξZ⟩
      rw [← hrange0]
      exact Set.mem_range_self ξ
    exact h5
  have hc'r : c' ∈ Set.range ⇑(S.resolutionDef21 (i + 1)).base := by
    rw [hrange1]
    exact subset_closure hc'W
  obtain ⟨z, hz⟩ := hc'r
  have hfz : (S.resolutionDef14 i).base z = ξ := by
    apply hemb0.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base x)
      ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.level i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have hstep := hK2 c' ((S.resolutionDef21 (i + 1)).base x) (by rw [hc']; exact hξZ)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at hstep
  exact hemb1.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hstep)

abbrev resolutionDef16 (i : ℕ) : (S.resolutionDef17 (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.resolutionDef14 i).base).obj (S.resolutionDef15 i)

theorem mem_aliveOverOffCenter (i : ℕ) (x : ↥(S.resolutionDef17 (i + 1))) :
    x ∈ S.resolutionDef16 i ↔
      (S.resolutionDef21 i).base ((S.resolutionDef14 i).base x) ∉
        ((S.ambientCenter i).support : Set ↥(S.level i)) := Iff.rfl

theorem exists_component_aliveMap [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (i : ℕ) (hi : i < S.len)
    (C : Set ↥(S.resolutionDef17 (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.resolutionDef17 (i + 1)))
    (η : ↥(S.resolutionDef17 (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.resolutionDef17 i), C' ∈ irreducibleComponents ↥(S.resolutionDef17 i) ∧
      IsGenericPoint ((S.resolutionDef14 i).base η) C' ∧ C' ∉ S.frozenComponents i := by
  classical
  have hns1 : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 (i + 1)) :=
    S.isolationField2 hN (i + 1) hi
  have hisoG : CategoryTheory.IsIso (S.blowdown i ∣_ S.offCenterOpen i) :=
    S.isIso_blowdown_restrict_offCenterOpen i hi
  have hcont0 : Continuous ⇑(S.resolutionDef21 i).base := (S.resolutionDef21 i).base.hom.continuous
  have hcontf : Continuous ⇑(S.resolutionDef14 i).base := (S.resolutionDef14 i).base.hom.continuous
  have hcontι' : Continuous ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base :=
    (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base.hom.continuous
  have hcontginv : Continuous ⇑(CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base :=
    (CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.resolutionDef17 (i + 1)),
      (S.resolutionDef21 i).base ((S.resolutionDef14 i).base x)
        = (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base x) := by
    intro x
    have h2 : (S.resolutionDef14 i ≫ S.resolutionDef21 i).base x
        = (S.resolutionDef21 (i + 1) ≫ S.blowdown i).base x := by
      rw [S.aliveMap_comp i]
    exact h2
  have hrange0 : Set.range ⇑(S.resolutionDef21 i).base
      = ((S.resolutionDef11 i).support : Set ↥(S.level i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have hrange1 : Set.range ⇑(S.resolutionDef21 (i + 1)).base
      = closure (⇑(S.blowdown i).base ⁻¹'
        (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i)))) :=
    S.range_aliveι_succ hN i hi
  have hemb1 : Topology.IsClosedEmbedding ⇑(S.resolutionDef21 (i + 1)).base :=
    S.isolationField1 (i + 1)
  have hemb0 : Topology.IsClosedEmbedding ⇑(S.resolutionDef21 i).base := S.isolationField1 i
  have hrU : Set.range ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base
      = ((S.offCenterOpen i : (S.level i).Opens) : Set ↥(S.level i)) := by
    rw [Scheme.Opens.range_ι]
  have hrU' : Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base
      = ((S.blowdown i ⁻¹ᵁ S.offCenterOpen i : (S.level (i + 1)).Opens) :
          Set ↥(S.level (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have hιinj : Function.Injective ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base :=
    (Scheme.Opens.ι (S.offCenterOpen i)).isEmbedding.injective
  have hιopen : IsOpenMap ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base := by
    refine (Scheme.Opens.ι (S.offCenterOpen i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [hrU]
    exact (S.offCenterOpen i).2
  have hgcomm : ∀ x : ↥((S.blowdown i ⁻¹ᵁ S.offCenterOpen i).toScheme),
      (Scheme.Opens.ι (S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base x)
        = (S.blowdown i).base
          ((Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base x) := by
    intro x
    have h2 : ((S.blowdown i ∣_ S.offCenterOpen i) ≫
          Scheme.Opens.ι (S.offCenterOpen i)).base x
        = (Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i) ≫ S.blowdown i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have hggi : ∀ y : ↥((S.offCenterOpen i).toScheme),
      (S.blowdown i ∣_ S.offCenterOpen i).base
          ((CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i) ≫
        (S.blowdown i ∣_ S.offCenterOpen i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have hgig : ∀ x : ↥((S.blowdown i ⁻¹ᵁ S.offCenterOpen i).toScheme),
      (CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base x) = x := by
    intro x
    have h2 : ((S.blowdown i ∣_ S.offCenterOpen i) ≫
        CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.level i),
      c ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) →
      ∃ c' : ↥(S.level (i + 1)), (S.blowdown i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.offCenterOpen i)).base := by
      rw [hrU]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base
      ((CategoryTheory.inv (S.blowdown i ∣_ S.offCenterOpen i)).base y), ?_⟩
    rw [← hgcomm, hggi, hy]
  have hK2 : ∀ c' e' : ↥(S.level (i + 1)),
      (S.blowdown i).base c' ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) →
      (S.blowdown i).base e' ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) →
      (S.blowdown i).base e'
          ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.level i)) →
      e' ∈ closure ({c'} : Set ↥(S.level (i + 1))) := by
    intro c' e' hc' he' hsp
    have hc'' : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base := by
      rw [hrU']
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.blowdown i ⁻¹ᵁ S.offCenterOpen i)).base := by
      rw [hrU']
      exact he'
    obtain ⟨x, hx⟩ := hc''
    obtain ⟨w, hw⟩ := he''
    have hsp2 : (Scheme.Opens.ι (S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.offCenterOpen i)).base
          ((S.blowdown i ∣_ S.offCenterOpen i).base x)} : Set ↥(S.level i)) := by
      rw [hgcomm w, hgcomm x, hx, hw]
      exact hsp
    have hsp3 := IsOpenMap.mem_closure_singleton_of_apply hιopen hιinj hsp2
    have hsp4 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp3).map hcontginv)
    rw [hgig w, hgig x] at hsp4
    have hsp5 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hsp4).map hcontι')
    rw [hx, hw] at hsp5
    exact hsp5
  have hWsub : (⇑(S.blowdown i).base ⁻¹'
        (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i))))
      ⊆ ⇑(S.resolutionDef21 (i + 1)).base ''
        (↑(S.resolutionDef16 i) : Set ↥(S.resolutionDef17 (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.resolutionDef21 (i + 1)).base := by
      rw [hrange1]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.mem_aliveOverOffCenter i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have hVdense : Dense (↑(S.resolutionDef16 i) : Set ↥(S.resolutionDef17 (i + 1))) := by
    intro x
    have h2 := closure_mono hWsub
    rw [← hrange1] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [hemb1.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [hemb1.injective hyx] at hy
  have hηZ : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base η)
      ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := by
    obtain ⟨y, hyC, hyV⟩ :=
      nonempty_inter_of_dense_of_mem_irreducibleComponents hVdense hC
    have hyc : y ∈ closure ({η} : Set ↥(S.resolutionDef17 (i + 1))) := by
      rw [hη]
      exact hyC
    obtain ⟨z, hzV, hzη⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.resolutionDef16 i) : Set ↥(S.resolutionDef17 (i + 1)))
        (S.resolutionDef16 i).2 hyV
    rw [Set.mem_singleton_iff] at hzη
    rw [hzη] at hzV
    exact (S.mem_aliveOverOffCenter i η).mp hzV
  have hF4 : ∀ ξ : ↥(S.resolutionDef17 i),
      (S.resolutionDef14 i).base η ∈ closure ({ξ} : Set ↥(S.resolutionDef17 i)) →
      ∃ z : ↥(S.resolutionDef17 (i + 1)), (S.resolutionDef14 i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.resolutionDef17 (i + 1))) := by
    intro ξ hmem
    have h1 : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base η)
        ∈ closure ({(S.resolutionDef21 i).base ξ} : Set ↥(S.level i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map hcont0)
    have hξZ : (S.resolutionDef21 i).base ξ ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := by
      obtain ⟨t, htc, hts⟩ := (mem_closure_iff.mp h1)
        (((S.ambientCenter i).support : Set ↥(S.level i))ᶜ)
        ((S.ambientCenter i).support.2).isOpen_compl hηZ
      rw [Set.mem_singleton_iff] at hts
      rwa [hts] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.resolutionDef21 i).base ξ) hξZ
    have hc'W : c' ∈ ⇑(S.blowdown i).base ⁻¹'
        (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i))) := by
      have h5 : (S.blowdown i).base c' ∈ (((S.resolutionDef11 i).support : Set ↥(S.level i)) \
          ((S.ambientCenter i).support : Set ↥(S.level i))) := by
        rw [hc']
        refine ⟨?_, hξZ⟩
        rw [← hrange0]
        exact Set.mem_range_self ξ
      exact h5
    have hc'r : c' ∈ Set.range ⇑(S.resolutionDef21 (i + 1)).base := by
      rw [hrange1]
      exact subset_closure hc'W
    obtain ⟨z, hz⟩ := hc'r
    have hfz : (S.resolutionDef14 i).base z = ξ := by
      apply hemb0.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base η)
        ∈ closure ({(S.blowdown i).base c'} : Set ↥(S.level i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have hstep := hK2 c' ((S.resolutionDef21 (i + 1)).base η) (by rw [hc']; exact hξZ)
      (by rw [← hcomm η]; exact hηZ) hspec
    rw [← hz] at hstep
    exact specializes_iff_mem_closure.mp
      (hemb1.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hstep))
  have hmemIC : closure ({(S.resolutionDef14 i).base η} : Set ↥(S.resolutionDef17 i))
      ∈ irreducibleComponents ↥(S.resolutionDef17 i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have hξ0 : (S.resolutionDef14 i).base η ∈ closure ({ξ} : Set ↥(S.resolutionDef17 i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, hηz⟩ := hF4 ξ hξ0
    have hCz : C ⊆ closure ({z} : Set ↥(S.resolutionDef17 (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηz) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.resolutionDef17 (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure hCz
    have hzη : z ∈ closure ({η} : Set ↥(S.resolutionDef17 (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have hξmem : ξ ∈ closure ({(S.resolutionDef14 i).base η} : Set ↥(S.resolutionDef17 i)) := by
      have hmap := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hzη).map hcontf)
      rwa [hfz] at hmap
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.resolutionDef17 i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr hξmem) isClosed_closure hd'
  have hnotfr : closure ({(S.resolutionDef14 i).base η} : Set ↥(S.resolutionDef17 i))
      ∉ S.frozenComponents i := by
    intro hfr
    have h2 := ((S.mem_frozenComponents i _).mp hfr).2
    exact hηZ (h2 ⟨(S.resolutionDef14 i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.resolutionDef14 i).base η} : Set ↥(S.resolutionDef17 i)), hmemIC, rfl, hnotfr⟩

def towerDown (j : ℕ) : (n : ℕ) → (S.level (j + n) ⟶ S.level j)
  | 0 => 𝟙 _
  | (n + 1) => S.blowdown (j + n) ≫ towerDown j n

@[simp] theorem towerDown_zero (j : ℕ) : S.towerDown j 0 = 𝟙 _ := rfl

@[simp] theorem towerDown_succ (j n : ℕ) :
    S.towerDown j (n + 1) = S.blowdown (j + n) ≫ S.towerDown j n := rfl

def resolutionDef13 (j : ℕ) : (n : ℕ) → (S.resolutionDef17 (j + n + 1) ⟶ S.resolutionDef17 j)
  | 0 => S.resolutionDef14 j
  | (n + 1) => S.resolutionDef14 (j + n + 1) ≫ resolutionDef13 j n

@[simp] theorem aliveIter_zero (j : ℕ) : S.resolutionDef13 j 0 = S.resolutionDef14 j := rfl

@[simp] theorem aliveIter_succ (j n : ℕ) :
    S.resolutionDef13 j (n + 1) = S.resolutionDef14 (j + n + 1) ≫ S.resolutionDef13 j n := rfl

private def AvoidsAmbientCenterUnfrozen (i j : ℕ) (f : S.level i ⟶ S.level j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.resolutionDef17 i), C ∉ S.frozenComponents i →
    ∀ η : ↥(S.resolutionDef17 i), IsGenericPoint η C →
      f.base ((S.resolutionDef21 i).base η) ∉ ((S.ambientCenter j).support : Set ↥(S.level j))

private def AvoidsAmbientCenter (i j : ℕ) (f : S.level i ⟶ S.level j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.resolutionDef17 i),
    ∀ η : ↥(S.resolutionDef17 i), IsGenericPoint η C →
      f.base ((S.resolutionDef21 i).base η) ∉ ((S.ambientCenter j).support : Set ↥(S.level j))

private theorem avoidsAmbientCenterUnfrozen_of_avoidsAmbientCenter (i j : ℕ)
    (f : S.level i ⟶ S.level j) (h : AvoidsAmbientCenter S i j f) :
    AvoidsAmbientCenterUnfrozen S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem avoidsAmbientCenter_blowdown_comp [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level l)) (i j : ℕ) (hi : i < S.len)
    (f : S.level i ⟶ S.level j) (hf : AvoidsAmbientCenterUnfrozen S i j f) :
    AvoidsAmbientCenter S (i + 1) j (S.blowdown i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.exists_component_aliveMap hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.resolutionDef14 i).base η) hgen
  have hbp : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base η)
      = (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base η) := by
    have h2 : (S.resolutionDef14 i ≫ S.resolutionDef21 i).base η
        = (S.resolutionDef21 (i + 1) ≫ S.blowdown i).base η := by
      rw [S.aliveMap_comp i]
    exact h2
  rw [hbp] at hnot
  exact hnot

theorem notMem_ambientCenter_support_towerDown [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.len) (C : Set ↥(S.resolutionDef17 (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.resolutionDef17 (j + n + 1)))
    (η : ↥(S.resolutionDef17 (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.towerDown j (n + 1)).base ((S.resolutionDef21 (j + n + 1)).base η) ∉
      ((S.ambientCenter j).support : Set ↥(S.level j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.len →
      AvoidsAmbientCenter S (j + m + 1) j (S.towerDown j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ η₀ hη₀
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.exists_component_aliveMap hN (j + 0) (by omega) C₀ hC₀ η₀ hη₀
      have hnot := S.notMem_ambientCenter_support_of_isGenericPoint (j + 0) C' hC' hfr
        ((S.resolutionDef14 (j + 0)).base η₀) hgen
      have hbp : (S.resolutionDef21 (j + 0)).base ((S.resolutionDef14 (j + 0)).base η₀)
          = (S.blowdown (j + 0)).base ((S.resolutionDef21 (j + 0 + 1)).base η₀) := by
        have h2 : (S.resolutionDef14 (j + 0) ≫ S.resolutionDef21 (j + 0)).base η₀
            = (S.resolutionDef21 (j + 0 + 1) ≫ S.blowdown (j + 0)).base η₀ := by
          rw [S.aliveMap_comp (j + 0)]
        exact h2
      rw [S.towerDown_succ j 0, S.towerDown_zero, Category.comp_id, ← hbp]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : AvoidsAmbientCenterUnfrozen S (j + (p + 1)) j (S.towerDown j (p + 1)) :=
        avoidsAmbientCenterUnfrozen_of_avoidsAmbientCenter S (j + p + 1) j
          (S.towerDown j (p + 1)) (ih (by omega))
      exact avoidsAmbientCenter_blowdown_comp S hN (j + (p + 1)) j (by omega)
        (S.towerDown j (p + 1)) hw
  exact key n hjn C hC η hη

end ChartSetup

end Hironaka

end
