import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCOpenImmersion
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IrreducibleComponentsToolbox
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Topology
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartAvoid
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartInputs
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartIsolationStep
import Gln.AlgebraicGeometry.Resolution.Isolation.SmoothCenter
import Gln.AlgebraicGeometry.Resolution.Isolation.Step
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingConcrete
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingGeom
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingInput
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeqLevels
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SmoothComponentsDisjoint
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineFrozenConditions
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartAliveTopology
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

namespace Isolation

private theorem smooth_aliveι_comp_levelStruct
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) :
    ∀ i, i ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len →
      AlgebraicGeometry.Smooth
        ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 i ≫
          (D.toChartSetup (kollarPrincipalizationOf hres hrad)).levelStruct i) := by
  have : AlgebraicGeometry.Smooth pY := hsm
  have hN := isNoetherian_level_toChartSetup D (kollarPrincipalizationOf hres hrad)
  intro i
  induction i with
  | zero =>
      intro _
      set S := D.toChartSetup (kollarPrincipalizationOf hres hrad) with _hS
      have hker : AlgebraicGeometry.Scheme.Hom.ker (S.resolutionDef21 0)
          = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv) := by
        rw [ChartSetup.aliveι_def, Scheme.IdealSheafData.ker_subschemeι,
          ChartSetup.aliveIdeal_zero]
      obtain ⟨e, he⟩ :=
        exists_iso_of_ker_eq (S.resolutionDef21 0) (S.emb ≫ S.ambientSeq.isoZero.inv) hker
      have hstruct : S.ambientSeq.isoZero.inv ≫ S.levelStruct 0 = S.ambientStruct := by
        rw [ChartSetup.levelStruct_def, Hironaka.BlowupSeq.structMap_zero,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have key : e.hom ≫ pY = S.resolutionDef21 0 ≫ S.levelStruct 0 := by
        rw [← he]
        simp only [Category.assoc]
        rw [hstruct, S.emb_comp]
      rw [← key]
      infer_instance
  | succ i ih =>
      intro hi
      set S := D.toChartSetup (kollarPrincipalizationOf hres hrad) with _hS
      have hi' : i < S.len := hi
      have ih' := ih (Nat.le_of_succ_le hi)
      have hredi : AlgebraicGeometry.IsReduced (S.resolutionDef17 i) :=
        ChartSetup.isReduced_aliveScheme S hN i (Nat.le_of_lt hi')
      have hredi1 : AlgebraicGeometry.IsReduced (S.resolutionDef17 (i + 1)) :=
        ChartSetup.isReduced_aliveScheme S hN (i + 1) hi
      set U : (S.level (i + 1)).Opens :=
        (TopologicalSpace.Opens.map (S.blowdown i).base).obj (S.offCenterOpen i) with _hU
      have hUsub : (U : Set ↥(S.level (i + 1))) ⊆
          ⇑(S.blowdown i).base ⁻¹'
            ((S.offCenterOpen i : (S.level i).Opens) : Set ↥(S.level i)) := fun _ hx => hx
      have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.blowdown i) :=
        ChartSetup.isOpenImmersion_ι_comp_blowdown S i hi' U hUsub
      have hrangeA : Set.range ⇑(S.resolutionDef21 (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro z ⟨y, rfl⟩
        exact (S.mem_offCenterOpen i _).mpr
          ((S.clear_succ i _).mp (clear_aliveι_of_smooth hres hB hrad D hsm (i + 1) hi y)).1
      set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.resolutionDef21 (i + 1)) hrangeA with _hjdef
      have hj : j ≫ U.ι = S.resolutionDef21 (i + 1) :=
        AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
      have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
        rw [hj]; infer_instance
      have : AlgebraicGeometry.IsClosedImmersion j :=
        AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
      have hbase : ∀ y : ↥(S.resolutionDef17 (i + 1)),
          U.ι.base (j.base y) = (S.resolutionDef21 (i + 1)).base y := by
        intro y
        rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
      have hkeymap : ∀ y : ↥(S.resolutionDef17 (i + 1)),
          (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base y)
            = (S.resolutionDef21 i).base ((S.resolutionDef14 i).base y) := by
        intro y
        have h : (S.resolutionDef14 i ≫ S.resolutionDef21 i).base y
            = (S.resolutionDef21 (i + 1) ≫ S.blowdown i).base y := by
          rw [S.aliveMap_comp i]
        exact h.symm
      set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.blowdown i).base ⁻¹'
          (((S.resolutionDef11 i).support : TopologicalSpace.Closeds ↥(S.level i)) :
            Set ↥(S.level i)) with hpre
      have hsuppcl : IsClosed pre := by
        rw [hpre]
        exact (S.resolutionDef11 i).support.2.preimage
          (U.ι ≫ S.blowdown i).base.hom.continuous
      have hker_eq : S.resolutionDef11 i = AlgebraicGeometry.Scheme.Hom.ker (S.resolutionDef21 i) := by
        rw [ChartSetup.aliveι_def, Scheme.IdealSheafData.ker_subschemeι]
      have h1 : Scheme.IdealSheafData.vanishingIdeal
          ((S.resolutionDef11 i).support) = S.resolutionDef11 i := by
        rw [Scheme.IdealSheafData.vanishingIdeal_support, hker_eq]
        exact radical_ker_eq_ker (S.resolutionDef21 i)
      have hKvan : (S.resolutionDef11 i).comap (U.ι ≫ S.blowdown i)
          = Scheme.IdealSheafData.vanishingIdeal
              (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
        calc (S.resolutionDef11 i).comap (U.ι ≫ S.blowdown i)
            = (Scheme.IdealSheafData.vanishingIdeal
                ((S.resolutionDef11 i).support)).comap (U.ι ≫ S.blowdown i) := by rw [h1]
          _ = Scheme.IdealSheafData.vanishingIdeal
                (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
              comap_vanishingIdeal_of_isOpenImmersion (U.ι ≫ S.blowdown i) _ _ rfl
      have hrange1 : Set.range ⇑j.base = pre := by
        rw [hpre]
        ext z
        simp only [Set.mem_range, Set.mem_preimage]
        constructor
        · rintro ⟨y, rfl⟩
          rw [show (U.ι ≫ S.blowdown i).base (j.base y)
              = (S.blowdown i).base (U.ι.base (j.base y)) from rfl, hbase y, hkeymap y,
            ← Scheme.IdealSheafData.range_subschemeι (S.resolutionDef11 i)]
          exact ⟨(S.resolutionDef14 i).base y, rfl⟩
        · intro hz
          have hzU : U.ι.base z ∈ ((U : (S.level (i + 1)).Opens) :
              Set ↥(S.level (i + 1))) := by
            rw [← Scheme.Opens.range_ι U]
            exact ⟨z, rfl⟩
          have hnc : (S.blowdown i).base (U.ι.base z) ∉
              (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.level i)) :
                Set ↥(S.level i)) :=
            (S.mem_offCenterOpen i _).mp (hUsub hzU)
          have hin : (S.blowdown i).base (U.ι.base z) ∈
              (((S.resolutionDef11 i).support : TopologicalSpace.Closeds ↥(S.level i)) :
                Set ↥(S.level i)) := hz
          have hrr : Set.range ⇑(S.resolutionDef21 (i + 1)).base
              = closure (⇑(S.blowdown i).base ⁻¹'
                  ((((S.resolutionDef11 i).support : TopologicalSpace.Closeds ↥(S.level i)) :
                      Set ↥(S.level i)) \
                    (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.level i)) :
                      Set ↥(S.level i)))) :=
            ChartSetup.range_aliveι_succ S hN i hi'
          have hx : U.ι.base z ∈ Set.range ⇑(S.resolutionDef21 (i + 1)).base := by
            rw [hrr]
            exact subset_closure ⟨hin, hnc⟩
          obtain ⟨w, hw⟩ := hx
          refine ⟨w, ?_⟩
          apply U.ι.isOpenEmbedding.injective
          rw [hbase w, hw]
      have hrange2 : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
            = pre := by
        rw [Hironaka.range_base_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
        rfl
      have : AlgebraicGeometry.IsReduced
          (Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
        AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
      obtain ⟨e, he⟩ := Hironaka.exists_iso_of_range_base_eq j
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
        (hrange1.trans hrange2.symm)
      have ihsub : AlgebraicGeometry.Smooth
          ((S.resolutionDef11 i).subschemeι ≫ S.levelStruct i) := by
        rw [← ChartSetup.aliveι_def]
        exact ih'
      have hsm2 := smooth_comap_subschemeι_of_isOpenImmersion
        (U.ι ≫ S.blowdown i) (S.resolutionDef11 i) (S.levelStruct i) ihsub
      rw [hKvan] at hsm2
      have hlev : S.blowdown i ≫ S.levelStruct i = S.levelStruct (i + 1) := by
        rw [ChartSetup.levelStruct_def, ChartSetup.levelStruct_def, ← Category.assoc,
          ← Hironaka.BlowupSeq.structMap_succ]
      have hgoal : S.resolutionDef21 (i + 1) ≫ S.levelStruct (i + 1)
          = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
              (⟨pre, hsuppcl⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
              ≫ ((U.ι ≫ S.blowdown i) ≫ S.levelStruct i)) := by
        rw [← hj, ← hlev, ← he]
        simp only [Category.assoc]
      rw [hgoal]
      have := hsm2
      infer_instance

theorem smooth_aliveι_comp_chartLevelStructMap
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len) :
    AlgebraicGeometry.Smooth
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t ≫
        chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) := by
  have hP : (D.toChartSetup (kollarPrincipalizationOf hres hrad)).levelStruct t
      = chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t := rfl
  rw [← hP]
  exact smooth_aliveι_comp_levelStruct hres hB hrad D hsm t ht

theorem disjoint_irreducibleComponents_aliveScheme
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    {C₁ C₂ : Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t)}
    (h₁ : C₁ ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  Hironaka.smoothComponentsDisjoint k _ _
    (smooth_aliveι_comp_chartLevelStructMap hres hB hrad D hsm t ht) C₁ h₁ C₂ h₂ hne

theorem isClopen_of_mem_irreducibleComponents_aliveScheme
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    {C : Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t)}
    (hC : C ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t)) :
    IsClopen C := by
  have hNoeth : TopologicalSpace.NoetherianSpace
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t) :=
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)).isolationField2
      (isNoetherian_level_toChartSetup D (kollarPrincipalizationOf hres hrad)) t ht
  have hsep : ∀ C₁ ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t),
      ∀ C₂ ∈ irreducibleComponents
        ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t),
      (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hx
    by_contra hne
    obtain ⟨x, hx₁, hx₂⟩ := hx
    exact Set.disjoint_left.mp
      (disjoint_irreducibleComponents_aliveScheme hres hB hrad D hsm t ht h₁ h₂ hne) hx₁ hx₂
  have hopen : IsOpen (⋃₀ ({C} :
      Set (Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t)))) :=
    Hironaka.isOpen_sUnion_of_subset_irreducibleComponents hsep (by
      intro C' hC'
      obtain rfl : C' = C := Set.mem_singleton_iff.mp hC'
      exact hC)
  rw [Set.sUnion_singleton] at hopen
  exact ⟨isClosed_of_mem_irreducibleComponents _ hC, hopen⟩

theorem smooth_vanishingIdeal_image_comp_chartLevelStructMap
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    (C : Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hCcl : IsClosed
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C, hCcl⟩ :
            TopologicalSpace.Closeds
              ↥((D.toChartSetup
                (kollarPrincipalizationOf hres hrad)).level t))).subschemeι ≫
        chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) := by
  have hclopen : IsClopen C :=
    isClopen_of_mem_irreducibleComponents_aliveScheme hres hB hrad D hsm t ht hC
  have hsmq : AlgebraicGeometry.Smooth
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t ≫
        chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) :=
    smooth_aliveι_comp_chartLevelStructMap hres hB hrad D hsm t ht
  have hPlevel : (D.toChartSetup (kollarPrincipalizationOf hres hrad)).levelStruct t
      = chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t := rfl
  have hftq : AlgebraicGeometry.LocallyOfFiniteType
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t ≫
        chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) := by
    have h1 :=
      (D.toChartSetup
        (kollarPrincipalizationOf hres hrad)).locallyOfFiniteType_aliveSchemeStruct t ht
    rw [Hironaka.ChartSetup.aliveSchemeStruct_eq, hPlevel] at h1
    exact h1
  have hsub := Hironaka.smooth_subschemeι_vanishingIdeal_comp_of_isClopen
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t ≫
        chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds
            ↥((D.toChartSetup
              (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds
            ↥((D.toChartSetup
              (kollarPrincipalizationOf hres hrad)).level t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.toChartSetup
                  (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))).subschemeι ≫
          (D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
                C, hCcl⟩ :
              TopologicalSpace.Closeds
                ↥((D.toChartSetup
                  (kollarPrincipalizationOf hres hrad)).level t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, Hironaka.range_base_subschemeι,
      Hironaka.range_base_subschemeι,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := Hironaka.exists_iso_of_range_base_eq _ _ hrange
  exact smooth_comp_of_iso_hom_eq e _ _ _ _ he hsub

private theorem agreeNear_image_of_clear
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u})
    (hClearAll : ∀ (s : ℕ), s ≤ (D.toChartSetup A).len →
      ∀ y : ↥((D.toChartSetup A).resolutionDef17 s),
        (D.toChartSetup A).Clear s (((D.toChartSetup A).resolutionDef21 s).base y))
    (hDisjAll : ∀ (s : ℕ), s ≤ (D.toChartSetup A).len →
      ∀ C₁ C₂ : Set ↥((D.toChartSetup A).resolutionDef17 s),
        C₁ ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 s) →
        C₂ ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 s) →
        C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ), t ≤ (D.toChartSetup A).len →
      ∀ C : Set ↥((D.toChartSetup A).resolutionDef17 t),
        C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 t) →
        ∀ hCcl : IsClosed (⇑((D.toChartSetup A).resolutionDef21 t).base '' C),
        ∀ x : ↥((D.toChartSetup A).level t),
          x ∈ ⇑((D.toChartSetup A).resolutionDef21 t).base '' C →
          AgreeNear ((chartPrincSeq k Y pY D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.toChartSetup A).resolutionDef21 t).base '' C, hCcl⟩ :
                TopologicalSpace.Closeds ↥((D.toChartSetup A).level t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ C hC hCcl x hx
    classical
    have hNoeth : TopologicalSpace.NoetherianSpace ↥((D.toChartSetup A).resolutionDef17 0) :=
      (D.toChartSetup A).isolationField2 (isNoetherian_level_toChartSetup D A) 0
        (Nat.zero_le _)
    have hemb := (D.toChartSetup A).isolationField1 0
    have hclr : IsClosed (Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base) := hemb.isClosed_range
    have hid0 := chartPrincSeq_ideal_zero_eq_vanishingIdeal D A hclr
    obtain ⟨Bad, hBaddef⟩ : ∃ B : Set ↥((D.toChartSetup A).level 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 0) \ {C}),
          ⇑((D.toChartSetup A).resolutionDef21 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have hBadcl : IsClosed Bad := by
      rw [hBaddef]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        hemb.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ Badᶜ := by
      intro hmem
      rw [hBaddef] at hmem
      obtain ⟨C'', hC''D, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, hzC'', hz⟩ := hxim
      obtain ⟨w, hwC, hw⟩ := hx
      have hzw : z = w := hemb.injective (hz.trans hw.symm)
      rw [hzw] at hzC''
      have hne : C'' ≠ C := fun h => hC''D.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp
        (hDisjAll 0 (Nat.zero_le _) C'' C hC''D.1 hC hne) hzC'' hwC
    have hinter : (Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base) ∩ Badᶜ
        = (⇑((D.toChartSetup A).resolutionDef21 0).base '' C) ∩ Badᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [hBaddef]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, hwC, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [hid0]
    exact agreeNear_vanishingIdeal_of_inter_eq _ _ ⟨Badᶜ, hBadcl.isOpen_compl⟩ _ hxU hinter
  | succ i ih =>
    intro hi C hC hCcl x hx
    classical
    have hN := isNoetherian_level_toChartSetup D A
    have hi' : i < (D.toChartSetup A).len := Nat.lt_of_succ_le hi
    have hilt : i < (chartPrincSeq k Y pY D A).length := hi'
    obtain ⟨η, hηgen⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', hC'm, hη', _⟩ :=
      (D.toChartSetup A).exists_component_aliveMap hN i hi' C hC η hηgen
    have hC'cl : IsClosed (⇑((D.toChartSetup A).resolutionDef21 i).base '' C') :=
      ((D.toChartSetup A).isolationField1 i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC'm)
    obtain ⟨y, hyC, hxy⟩ := hx
    have hclx : (D.toChartSetup A).Clear (i + 1) x := by
      rw [← hxy]
      exact hClearAll (i + 1) hi y
    have hnot := (((D.toChartSetup A).clear_succ i x).mp hclx).1
    have hblow : ((D.toChartSetup A).blowdown i).base x ∈
        ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' :=
      ChartSetup.mem_image_aliveι_of_mem_image_aliveι_succ (D.toChartSetup A) i C η hηgen
        C' hη' x ⟨y, hyC, hxy⟩
    obtain ⟨V, hxV, hVeq⟩ := (agreeNear_iff _ _ _).mp
      (ih (Nat.le_of_succ_le hi) C' hC'm hC'cl _ hblow)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.toChartSetup A).level i).Opens, V' = V := ⟨V, rfl⟩
    have hxV' : ((D.toChartSetup A).blowdown i).base x ∈ V' := by
      rw [hV']; exact hxV
    have hV'eq : ((chartPrincSeq k Y pY D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C', hC'cl⟩ :
              TopologicalSpace.Closeds ↥((D.toChartSetup A).level i))).comap V'.ι := by
      rw [hV']; exact hVeq
    obtain ⟨U, hUdef⟩ : ∃ U : ((D.toChartSetup A).level (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.toChartSetup A).blowdown i).base).obj
          (V' ⊓ (D.toChartSetup A).offCenterOpen i) := ⟨_, rfl⟩
    have hUsub : (U : Set ↥((D.toChartSetup A).level (i + 1))) ⊆
        ⇑((D.toChartSetup A).blowdown i).base ⁻¹'
          (((D.toChartSetup A).offCenterOpen i : ((D.toChartSetup A).level i).Opens) :
            Set ↥((D.toChartSetup A).level i)) := by
      rw [hUdef]
      intro z hz
      exact hz.2
    have hmemU : ∀ z : ↥U, ((D.toChartSetup A).blowdown i).base (U.ι.base z) ∉
        (((D.toChartSetup A).ambientCenter i).support :
          Set ↥((D.toChartSetup A).level i)) := by
      intro z
      exact hUsub z.2
    have hxU : x ∈ U := by
      rw [hUdef]
      exact ⟨hxV', ((D.toChartSetup A).mem_offCenterOpen i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.toChartSetup A).blowdown i) :=
      ChartSetup.isOpenImmersion_ι_comp_blowdown (D.toChartSetup A) i hi' U hUsub
    have hexc : ((chartPrincSeq k Y pY D A).exceptional i).comap U.ι = ⊤ := by
      refine Hironaka.comap_ι_eq_top_of_disjoint _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(chartPrincSeq k Y pY D A).exceptional_eq i] at hmem
      exact absurd (mem_support_of_mem_support_comap
        ((chartPrincSeq k Y pY D A).blowupMap i) _ z hmem) (hUsub hz)
    have hJ : ((chartPrincSeq k Y pY D A).ideal (i + 1)).comap U.ι
        = ((chartPrincSeq k Y pY D A).ideal i).comap
            (U.ι ≫ (D.toChartSetup A).blowdown i) :=
      comap_eq_comap_comp_of_mul_eq _ U _ _ _
        ((chartPrincSeq k Y pY D A).ideal_succ i hilt) hexc
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.toChartSetup A).blowdown i).base).obj V' := by
      rw [hUdef]
      intro z hz
      exact hz.1
    have hcomapφ : ((chartPrincSeq k Y pY D A).ideal i).comap
          (U.ι ≫ (D.toChartSetup A).blowdown i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C', hC'cl⟩ :
              TopologicalSpace.Closeds ↥((D.toChartSetup A).level i))).comap
            (U.ι ≫ (D.toChartSetup A).blowdown i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_ι_comp_eq_of_comap_ι_eq
        ((D.toChartSetup A).blowdown i) V' U hle _ _ hV'eq
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C', hC'cl⟩ :
            TopologicalSpace.Closeds ↥((D.toChartSetup A).level i))).comap
          (U.ι ≫ (D.toChartSetup A).blowdown i)
        = Scheme.IdealSheafData.vanishingIdeal
            (Hironaka.closedPreimage U.ι
              (⟨⇑((D.toChartSetup A).resolutionDef21 (i + 1)).base '' C, hCcl⟩ :
                TopologicalSpace.Closeds ↥((D.toChartSetup A).level (i + 1)))) := by
      refine Hironaka.comap_vanishingIdeal_of_isOpenImmersion_of_coe_eq
        (U.ι ≫ (D.toChartSetup A).blowdown i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.toChartSetup A).blowdown i).base z
          = ((D.toChartSetup A).blowdown i).base (U.ι.base z) := rfl
      have hiff := ChartSetup.mem_image_aliveι_iff_of_notMem_ambientCenter
        (D.toChartSetup A) hN i hi' C η hηgen C' hη' (U.ι.base z) (hmemU z)
      constructor
      · intro hz
        have hz1 : U.ι.base z ∈ ⇑((D.toChartSetup A).resolutionDef21 (i + 1)).base '' C := hz
        have hz2 : ((D.toChartSetup A).blowdown i).base (U.ι.base z)
            ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := hiff.mpr hz1
        have hz3 : (U.ι ≫ (D.toChartSetup A).blowdown i).base z
            ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have hz1 : (U.ι ≫ (D.toChartSetup A).blowdown i).base z
            ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := hz
        have hz2 : ((D.toChartSetup A).blowdown i).base (U.ι.base z)
            ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := by
          rw [← hcb]; exact hz1
        exact hiff.mp hz2
    refine (agreeNear_iff _ _ _).mpr ⟨U, hxU, ?_⟩
    exact hJ.trans (hcomapφ.trans (hLHS.trans
      (Hironaka.comap_vanishingIdeal_of_isOpenImmersion U.ι
        (⟨⇑((D.toChartSetup A).resolutionDef21 (i + 1)).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds ↥((D.toChartSetup A).level (i + 1)))).symm))

theorem agreeNear_ideal_vanishingIdeal_image
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    (C : Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hCcl : IsClosed
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C))
    (x : ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t))
    (hx : x ∈ ⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C) :
    AgreeNear ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t)
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds
            ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t))) x :=
  agreeNear_image_of_clear D (kollarPrincipalizationOf hres hrad)
    (fun s hs y => clear_aliveι_of_smooth hres hB hrad D hsm s hs y)
    (fun s hs _C₁ _C₂ h₁ h₂ hne =>
      disjoint_irreducibleComponents_aliveScheme hres hB hrad D hsm s hs h₁ h₂ hne)
    t ht C hC hCcl x hx

theorem mem_frozenLocus_of_mem_support_ambientCenter
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t < (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    (y : ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hy : ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base y ∈
      ((((D.toChartSetup (kollarPrincipalizationOf hres hrad)).ambientCenter t).support) :
        Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t))) :
    y ∈ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).frozenLocus t := by
  classical
  have hqc : AlgebraicGeometry.QuasiCompact pY := inferInstance
  refine subset_frozenLocus_of_mem_frozenComponents
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)) t ?_ mem_irreducibleComponent
  rw [ChartSetup.mem_frozenComponents]
  refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
  by_contra hsub
  have hCmem : irreducibleComponent y ∈
      irreducibleComponents
        ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t) :=
    irreducibleComponent_mem_irreducibleComponents y
  have hCfr : irreducibleComponent y ∉
      (D.toChartSetup (kollarPrincipalizationOf hres hrad)).frozenComponents t := by
    intro hmem
    exact hsub
      (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).mem_frozenComponents t
        (irreducibleComponent y)).1 hmem).2
  have hCcl : IsClosed (irreducibleComponent y) :=
    isClosed_of_mem_irreducibleComponents _ hCmem
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hCmem.1 hCcl
  have hemb : Topology.IsClosedEmbedding
      ⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base :=
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)).isolationField1 t
  have himcl : IsClosed (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
      irreducibleComponent y) := hemb.isClosedMap _ hCcl
  have himirr : IsIrreducible
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
        irreducibleComponent y) := hCmem.1.image _ hemb.continuous.continuousOn
  have hgim : IsGenericPoint
      (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ξ)
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
        irreducibleComponent y) :=
    Hironaka.isGenericPoint_image_of_isClosedEmbedding hemb hξ
  have hxi : ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ξ ∉
      ((((D.toChartSetup (kollarPrincipalizationOf hres hrad)).ambientCenter t).support) :
        Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t)) :=
    (D.toChartSetup
      (kollarPrincipalizationOf hres hrad)).notMem_ambientCenter_support_of_isGenericPoint t
      (irreducibleComponent y) hCmem hCfr ξ hξ
  have hagreeId : ∀ x ∈
        (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
          irreducibleComponent y),
      AgreeNear ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
              irreducibleComponent y, himcl⟩ :
            TopologicalSpace.Closeds
              ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t))) x := by
    intro x hx
    exact agreeNear_ideal_vanishingIdeal_image hres hB hrad D hsm t (le_of_lt ht)
      (irreducibleComponent y) hCmem himcl x hx
  have hsubsupp : (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
        irreducibleComponent y) ⊆
      ((((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t).support) :
        Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t)) := by
    refine subset_support_of_agreeNear vanishingGeomInput _ _ _ himcl ?_
    intro x hx
    rw [vanishingRule_apply]
    exact hagreeId x hx
  have hnz : Hironaka.NonzeroOnComponents
      ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t) :=
    nonzeroOnComponents_ideal (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad))
      D.nonzeroOnComponents_ker t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t),
      ¬ E ⊆ (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
        irreducibleComponent y) := by
    intro E hE hEsub
    exact (Hironaka.nonzeroOnComponents_iff _).1 hnz E hE (hEsub.trans hsubsupp)
  have hdisj : Disjoint
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
        irreducibleComponent y)
      (⋃ E ∈ (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).boundary t,
        (E.support :
          Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ha
    obtain ⟨E, hE, haE⟩ := Set.mem_iUnion₂.mp ha
    exact notMem_boundary_support_aliveι hres hB hrad D hsm t (le_of_lt ht) z E hE haE
  have hspec := (AlgorithmRules.stageOut_maxOrderRed_spec (kollarRules hres) hB
      (schemeDim D.ambient)).cert
      (markedTripleOf k D.ambient D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (markedTripleOf_valid k D.ambient D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker [] D.sncEmpty)
      (le_of_eq (markedTripleOf_dim k D.ambient D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have hcert : Hironaka.PrincCert
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t)
      (chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t)
      ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t) 1
      (⋃ E ∈ (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).boundary t,
        (E.support :
          Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t)))
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).ambientCenter t) := hspec
  have hp : AlgebraicGeometry.Smooth
      (chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) := by
    rw [chartLevelStructMap_eq]
    exact MarkedSeq.smooth_structMapOver
      (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)) t (le_of_lt ht)
  exact false_of_mem_support_center
    (chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) hp
    ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t)
    ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).ambientCenter t)
    (⋃ E ∈ (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).boundary t,
      (E.support :
        Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t)))
    hcert
    (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ''
      irreducibleComponent y)
    himcl himirr
    (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base ξ)
    (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base y)
    hgim ⟨y, mem_irreducibleComponent, rfl⟩
    (smooth_vanishingIdeal_image_comp_chartLevelStructMap hres hB hrad D hsm t (le_of_lt ht)
      (irreducibleComponent y) hCmem himcl)
    hcomp hxi hdisj hagreeId hy

end Isolation

end Hironaka

end
