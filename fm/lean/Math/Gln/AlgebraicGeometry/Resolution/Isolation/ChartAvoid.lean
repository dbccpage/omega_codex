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

def chartLevelStructMap (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) (t : ℕ) :
    (chartPrincSeq k Y pY D A).obj t ⟶ Spec (CommRingCat.of k) :=
  (chartPrincSeq k Y pY D A).structMapOver t

theorem chartLevelStructMap_eq (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) (t : ℕ) :
    chartLevelStructMap k Y pY D A t = (chartPrincSeq k Y pY D A).structMapOver t :=
  rfl

theorem subset_frozenLocus_of_mem_frozenComponents {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ChartSetup k Y pY) (t : ℕ)
    {C : Set ↥(S.resolutionDef17 t)} (hC : C ∈ S.frozenComponents t) :
    C ⊆ S.frozenLocus t := by
  rw [ChartSetup.frozenLocus_eq]
  exact Set.subset_sUnion_of_mem hC

theorem exists_iso_of_ker_eq {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, hψg⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, hφf⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, hφf, hψg, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, hψg, hφf, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, hψg⟩

theorem ker_eq_comap_ker_of_isPullback_isOpenImmersion {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := Hironaka.quasiCompact_of_isPullback H
  exact Hironaka.ker_eq_comap_ker_of_isPullback H

private theorem smooth_of_smooth_isoHom_comp {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem smooth_comp_of_iso_hom_eq {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine smooth_of_smooth_isoHom_comp e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem radical_ker_eq_ker {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem nonzeroOnComponents_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : Hironaka.MarkedSeq p I E) (hI : Hironaka.NonzeroOnComponents I) :
    ∀ i : ℕ, i ≤ s.toBlowupSeq.length → Hironaka.NonzeroOnComponents (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.toBlowupSeq.isoZero.hom := by
      rw [s.ideal_zero, Hironaka.BlowupSeq.structMap_zero]
    rw [h0]
    exact Hironaka.nonzeroOnComponents_comap_of_iso s.toBlowupSeq.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.toBlowupSeq.length := hi
    have htr : (s.toBlowupSeq.center i).comap (s.toBlowupSeq.blowupMap i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.toBlowupSeq.blowupMap i) := by
      have h2 := s.ideal_succ i hi'
      rw [Hironaka.exceptionalIdeal_eq] at h2
      rw [pow_one]
      exact h2
    exact Hironaka.nonzeroOnComponents_of_controlledTransform Hironaka.effectiveCartierNoComponent
      (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i)
      (s.toBlowupSeq.isBlowup_blowupMap i hi') 1 (s.ideal i) (s.ideal (i + 1)) htr
      (ih (Nat.le_of_succ_le hi))

theorem false_of_mem_support_center {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (hcert : Hironaka.PrincCert W p I 1 Mem Z)
    (T : Set ↥W) (hTcl : IsClosed T) (hTirr : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (hsmT : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, hTcl⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (hagree : ∀ z ∈ T, AgreeNear I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, hTcl⟩ : TopologicalSpace.Closeds ↥W)) z)
    (hpt : x ∈ (Z.support : Set ↥W)) : False := by
  have hIso := smoothIsolated_vanishingRule_of_princCert
    (hcert.comap_isOpenImmersion (⊤ : W.Opens).ι)
  refine false_of_smoothIsolated_opens vanishingGeomInput vanishingGeomSmoothInput p I Z 1 Mem
    ⟨T, ξ, x, hTcl, hTirr, hξ, hx⟩ ⊤ ?_ hIso hp rfl ?_ hcomp hxi hdisj ?_ hpt
  · simp
  · rw [vanishingRule_apply]
    exact hsmT
  · intro z hz
    rw [vanishingRule_apply]
    exact hagree z hz

private theorem smooth_aliveι_zero {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    (S : ChartSetup k Y pY) (hsm : AlgebraicGeometry.Smooth pY) :
    AlgebraicGeometry.Smooth (S.resolutionDef21 0 ≫ S.levelStruct 0) := by
  have : AlgebraicGeometry.Smooth pY := hsm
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

private theorem smooth_aliveι_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    (S : ChartSetup k Y pY)
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (i : ℕ) (hi' : i < S.len)
    (ih' : AlgebraicGeometry.Smooth (S.resolutionDef21 i ≫ S.levelStruct i))
    (hcl : ∀ y : ↥(S.resolutionDef17 (i + 1)),
      (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base y) ∉
        ((S.ambientCenter i).support : Set ↥(S.level i))) :
    AlgebraicGeometry.Smooth (S.resolutionDef21 (i + 1) ≫ S.levelStruct (i + 1)) := by
  have := ih'
  have hredi : AlgebraicGeometry.IsReduced (S.resolutionDef17 i) :=
    ChartSetup.isReduced_aliveScheme S hN i (Nat.le_of_lt hi')
  have hredi1 : AlgebraicGeometry.IsReduced (S.resolutionDef17 (i + 1)) :=
    ChartSetup.isReduced_aliveScheme S hN (i + 1) hi'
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
    exact (S.mem_offCenterOpen i _).mpr (hcl y)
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

private theorem agreeNear_of_clear
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u})
    (hDisj0 : ∀ C₁ C₂ : Set ↥((D.toChartSetup A).resolutionDef17 0),
      C₁ ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 0) →
      C₂ ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.toChartSetup A).resolutionDef17 s),
        (D.toChartSetup A).Clear s (((D.toChartSetup A).resolutionDef21 s).base y)) →
      t ≤ (D.toChartSetup A).len →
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
    intro _ _ C hC hCcl x hx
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
      exact Set.disjoint_left.mp (hDisj0 C'' C hC''D.1 hC hne) hzC'' hwC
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
    intro hcl hi C hC hCcl x hx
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
      exact hcl (i + 1) le_rfl y
    have hnot := (((D.toChartSetup A).clear_succ i x).mp hclx).1
    have hblow : ((D.toChartSetup A).blowdown i).base x ∈
        ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' :=
      ChartSetup.mem_image_aliveι_of_mem_image_aliveι_succ (D.toChartSetup A) i C η hηgen
        C' hη' x ⟨y, hyC, hxy⟩
    obtain ⟨V, hxV, hVeq⟩ := (agreeNear_iff _ _ _).mp
      (ih (fun s hs => hcl s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' hC'm hC'cl _ hblow)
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

private theorem smooth_vanishingIdeal_image_of_smooth_aliveι
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u})
    (t : ℕ) (ht : t ≤ (D.toChartSetup A).len)
    (hsmq : AlgebraicGeometry.Smooth
      ((D.toChartSetup A).resolutionDef21 t ≫ chartLevelStructMap k Y pY D A t))
    (C : Set ↥((D.toChartSetup A).resolutionDef17 t))
    (hC : C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 t))
    (hCcl : IsClosed (⇑((D.toChartSetup A).resolutionDef21 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toChartSetup A).resolutionDef21 t).base '' C, hCcl⟩ :
            TopologicalSpace.Closeds ↥((D.toChartSetup A).level t))).subschemeι ≫
        chartLevelStructMap k Y pY D A t) := by
  have := hsmq
  have hPlevel : (D.toChartSetup A).levelStruct t = chartLevelStructMap k Y pY D A t := rfl
  have hftq : AlgebraicGeometry.LocallyOfFiniteType
      ((D.toChartSetup A).resolutionDef21 t ≫ chartLevelStructMap k Y pY D A t) := by
    have h1 := (D.toChartSetup A).locallyOfFiniteType_aliveSchemeStruct t ht
    rw [Hironaka.ChartSetup.aliveSchemeStruct_eq, hPlevel] at h1
    exact h1
  have hclopen : IsClopen C :=
    Hironaka.isClopen_of_mem_irreducibleComponents_smooth
      ((D.toChartSetup A).resolutionDef21 t ≫ chartLevelStructMap k Y pY D A t) C hC
  have hsub := Hironaka.smooth_subschemeι_vanishingIdeal_comp_of_isClopen
      ((D.toChartSetup A).resolutionDef21 t ≫ chartLevelStructMap k Y pY D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.toChartSetup A).resolutionDef17 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toChartSetup A).resolutionDef21 t).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds ↥((D.toChartSetup A).level t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.toChartSetup A).resolutionDef17 t))).subschemeι ≫
          (D.toChartSetup A).resolutionDef21 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.toChartSetup A).resolutionDef21 t).base '' C, hCcl⟩ :
              TopologicalSpace.Closeds ↥((D.toChartSetup A).level t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base, Hironaka.range_base_subschemeι,
      Hironaka.range_base_subschemeι,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := Hironaka.exists_iso_of_range_base_eq _ _ hrange
  exact smooth_comp_of_iso_hom_eq e _ _ _ _ he hsub

private theorem notMem_support_ambientCenter_of_notMem_frozenComponents
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (t : ℕ) (ht : t < (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    (hsmq : AlgebraicGeometry.Smooth
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t ≫
        chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t))
    (hcl : ∀ s, s ≤ t →
      ∀ y : ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 s),
      (D.toChartSetup (kollarPrincipalizationOf hres hrad)).Clear s
        (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 s).base y))
    (hDisj0 : ∀ C₁ C₂ :
        Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 0),
      C₁ ∈ irreducibleComponents
        ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (hfr : C ∉ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).frozenComponents t)
    (z : ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t)) (hz : z ∈ C) :
    ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base z ∉
      (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).ambientCenter t).support :
        Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t)) := by
  classical
  intro hmem
  have hemb := (D.toChartSetup (kollarPrincipalizationOf hres hrad)).isolationField1 t
  have hCcl : IsClosed
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C) :=
    hemb.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have hagree := agreeNear_of_clear D (kollarPrincipalizationOf hres hrad) hDisj0 t hcl
    (le_of_lt ht) C hC hCcl
  have hsmV := smooth_vanishingIdeal_image_of_smooth_aliveι D
    (kollarPrincipalizationOf hres hrad) t (le_of_lt ht) hsmq C hC hCcl
  have hsmp : AlgebraicGeometry.Smooth
      (chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) := by
    rw [chartLevelStructMap_eq]
    exact MarkedSeq.smooth_structMapOver
      (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)) t (le_of_lt ht)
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
  have hgen : IsGenericPoint
      (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base η)
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C) :=
    Hironaka.isGenericPoint_image_of_isClosedEmbedding hemb hη
  have hirr : IsIrreducible
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C) :=
    hC.1.image _ hemb.continuous.continuousOn
  have hIsupp :
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C) ⊆
      ((((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t).support) :
        Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t)) := by
    refine subset_support_of_agreeNear vanishingGeomInput _ _ _ hCcl ?_
    intro x hx
    rw [vanishingRule_apply]
    exact hagree x hx
  have hnz : Hironaka.NonzeroOnComponents
      ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t) :=
    nonzeroOnComponents_ideal (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad))
      D.nonzeroOnComponents_ker t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t),
      ¬ E ⊆ (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C) := by
    intro E hE hEsub
    exact (Hironaka.nonzeroOnComponents_iff _).1 hnz E hE (hEsub.trans hIsupp)
  have hxi : ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base η ∉
      ((((D.toChartSetup (kollarPrincipalizationOf hres hrad)).ambientCenter t).support) :
        Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).level t)) :=
    (D.toChartSetup
      (kollarPrincipalizationOf hres hrad)).notMem_ambientCenter_support_of_isGenericPoint t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C)
      (⋃ E ∈ (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).boundary t,
        (E.support :
          Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, hwC, rfl⟩ ha
    obtain ⟨E, hE, haE⟩ := Set.mem_iUnion₂.mp ha
    exact not_clear_of_mem_boundary_support D (kollarPrincipalizationOf hres hrad) t
      (le_of_lt ht) E hE _ haE (hcl t le_rfl w)
  exact false_of_mem_support_center
    (chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) t) hsmp
    ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal t)
    ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).ambientCenter t)
    (⋃ E ∈ (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).boundary t,
      (E.support :
        Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t)))
    hcert
    (⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base '' C) hCcl hirr
    (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base η)
    (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base z)
    hgen ⟨z, hz, rfl⟩ hsmV hcomp hxi hdisj hagree hmem

theorem clear_aliveι_of_smooth
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    (y : ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t)) :
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)).Clear t
      (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base y) := by
  classical
  have := hsm
  have hN := isNoetherian_level_toChartSetup D (kollarPrincipalizationOf hres hrad)
  have hsm0 : AlgebraicGeometry.Smooth
      ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 0 ≫
        (D.toChartSetup (kollarPrincipalizationOf hres hrad)).levelStruct 0) :=
    smooth_aliveι_zero (D.toChartSetup (kollarPrincipalizationOf hres hrad)) hsm
  have hDisj0 : ∀ C₁ C₂ :
        Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 0),
      C₁ ∈ irreducibleComponents
        ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ hne
    exact Hironaka.smoothComponentsDisjoint k _ _ hsm0 C₁ h₁ C₂ h₂ hne
  have main : ∀ s : ℕ, s ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len →
      AlgebraicGeometry.Smooth
        ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 s ≫
          (D.toChartSetup (kollarPrincipalizationOf hres hrad)).levelStruct s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 r),
        (D.toChartSetup (kollarPrincipalizationOf hres hrad)).Clear r
          (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨hsm0, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.toChartSetup (kollarPrincipalizationOf hres hrad)).clear_zero _
    | succ i ih =>
      intro hi
      have hi' : i < (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len :=
        Nat.lt_of_succ_le hi
      obtain ⟨ihsm, ihcl⟩ := ih (Nat.le_of_succ_le hi)
      have hsmq' : AlgebraicGeometry.Smooth
          ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 i ≫
            chartLevelStructMap k Y pY D (kollarPrincipalizationOf hres hrad) i) := ihsm
      have hclear : ∀ w :
          ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 (i + 1)),
          (D.toChartSetup (kollarPrincipalizationOf hres hrad)).Clear (i + 1)
            (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 (i + 1)).base w) := by
        intro w
        have hCw : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober hCw.1 (isClosed_of_mem_irreducibleComponents _ hCw)
        obtain ⟨C', hC'm, hη', hfr⟩ :=
          (D.toChartSetup (kollarPrincipalizationOf hres hrad)).exists_component_aliveMap hN i hi'
            (irreducibleComponent w) hCw η₁ hη₁
        have hcont : Continuous
            ⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef14 i).base :=
          ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef14 i).base.hom.continuous
        have hsubcl : closure ({η₁} :
            Set ↥((D.toChartSetup
              (kollarPrincipalizationOf hres hrad)).resolutionDef17 (i + 1))) ⊆
            ⇑((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef14 i).base ⁻¹'
              closure ({((D.toChartSetup
                  (kollarPrincipalizationOf hres hrad)).resolutionDef14 i).base η₁} :
                Set ↥((D.toChartSetup
                  (kollarPrincipalizationOf hres hrad)).resolutionDef17 i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v hv
          have hv' : v = η₁ := hv
          subst hv'
          exact subset_closure rfl
        have hwC : w ∈ closure ({η₁} :
            Set ↥((D.toChartSetup
              (kollarPrincipalizationOf hres hrad)).resolutionDef17 (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have hzC' : ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef14 i).base w
            ∈ C' := by
          have hmm := hsubcl hwC
          rw [Set.mem_preimage, hη'] at hmm
          exact hmm
        have hkey : ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 i).base
            (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef14 i).base w)
            = ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).blowdown i).base
                (((D.toChartSetup
                  (kollarPrincipalizationOf hres hrad)).resolutionDef21 (i + 1)).base w) := by
          have h : (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef14 i) ≫
              ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 i)).base w
              = (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 (i + 1)) ≫
                ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).blowdown i)).base w := by
            rw [(D.toChartSetup (kollarPrincipalizationOf hres hrad)).aliveMap_comp i]
          simpa using h
        refine ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).clear_succ i _).mpr
          ⟨?_, ?_⟩
        · rw [← hkey]
          exact notMem_support_ambientCenter_of_notMem_frozenComponents hres hB hrad D i hi'
            hsmq' ihcl hDisj0 C' hC'm hfr _ hzC'
        · rw [← hkey]
          exact ihcl i le_rfl _
      refine ⟨smooth_aliveι_succ (D.toChartSetup (kollarPrincipalizationOf hres hrad)) hN i hi'
        ihsm ?_, ?_⟩
      · intro w
        exact (((D.toChartSetup (kollarPrincipalizationOf hres hrad)).clear_succ i _).mp
          (hclear w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | hge
        · exact ihcl r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr hge
          exact hclear w
  exact (main t ht).2 t le_rfl y

theorem notMem_boundary_support_aliveι
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    (y : ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t))
    (E : ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t).IdealSheafData)
    (hE : E ∈ (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).boundary t) :
    ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef21 t).base y ∉
      (E.support :
        Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj t)) := by
  intro hx
  exact not_clear_of_mem_boundary_support D (kollarPrincipalizationOf hres hrad) t ht E hE _ hx
    (clear_aliveι_of_smooth hres hB hrad D hsm t ht y)

end Isolation

end Hironaka

end
