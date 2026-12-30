import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSubscheme
import Gln.AlgebraicGeometry.Resolution.Descent.ChartLocality
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.ExtractLocality
import Gln.AlgebraicGeometry.Resolution.Descent.FlatTopology
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Descent.SmoothChartBaseChange
import Gln.AlgebraicGeometry.Resolution.Isolation.AliveSmoothComponents
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartAvoid
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartInputs
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartIsolationStep
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingConcrete
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.ClosedEmbeddingCodim
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PushforwardComp
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.RadicalCenter
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineEmbedding
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineExtractInputs
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineSpaceInputs
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartAliveTopology
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartTowers
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.KollarPrincipalization
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Hironaka

private theorem smooth_opens_ι {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem smooth_ι_comp_of_le_smoothLocus {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem mem_singularLocus_iff {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(singularLocus f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem restrict_ker {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  Isolation.ker_eq_comap_ker_of_isPullback_isOpenImmersion f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem prunedSeq_eq {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ChartSetup k Y pY)
    (h : S.IsExtractionBlowup) : S.prunedSeq h = (S.rawSeq h).prune := rfl

private noncomputable def restrictDatum {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (D : EmbeddingDatum k Y pY)
    (hsncSm : DescentDef2.{u}) (r : Γ(D.ambient, ⊤)) :
    EmbeddingDatum k (D.emb ⁻¹ᵁ D.ambient.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι ≫ pY) where
  ambient := (D.ambient.basicOpen r).toScheme
  ambientStruct := (D.ambient.basicOpen r).ι ≫ D.ambientStruct
  emb := D.emb ∣_ D.ambient.basicOpen r
  isAffine_ambient := (AlgebraicGeometry.isAffineOpen_top D.ambient).basicOpen r
  smooth_ambientStruct := by
    have := D.smooth_ambientStruct
    have := smooth_opens_ι (D.ambient.basicOpen r)
    infer_instance
  locallyOfFiniteType_ambientStruct := inferInstance
  quasiCompact_ambientStruct := by
    have : AlgebraicGeometry.IsAffine (D.ambient.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.ambient).basicOpen r
    exact inferInstance
  isClosedImmersion_emb := inferInstance
  nonzeroOnComponents_ker := by
    rw [restrict_ker]
    exact D.nonzeroOnComponents_ker.comap_of_isOpenImmersion _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  sncEmpty := by
    have := D.smooth_ambientStruct
    have := smooth_opens_ι (D.ambient.basicOpen r)
    exact hsncSm k _ _ inferInstance

private theorem pullbackSeq_of_smooth_hyp
    (A : PrincAlg.{u}) (hA : IsPrincAlg A) (hw : ChartExtractionWorks A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : EmbeddingDatum k Y p) (D' : EmbeddingDatum k Y' p')
    (φ : D'.ambient ⟶ D.ambient) (hsmφ : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.ambientStruct = D'.ambientStruct)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    IsPullbackSeq ψ (embeddedRuleOfPrinc A hw k Y' p' D')
      (embeddedRuleOfPrinc A hw k Y p D) := by
  have := hsmφ
  exact embeddedRuleOfPrinc_isPullbackSeq_of_smooth A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem centersOver_of_prune {X : Scheme.{u}} (s : BlowupSeq X) (Z : Set ↥X)
    (h : s.prune.CentersOver Z) : s.CentersOver Z := by
  intro i hi x hx
  have hne : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.obj i)) : Set ↥(s.obj i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.exists_retained_eq hi hne
  subst hji
  have h1 := h j (by rw [BlowupSeq.prune_length]; exact hj) x
    (by rw [BlowupSeq.prune_center]; exact hx)
  rwa [BlowupSeq.prune_structMap] at h1

private theorem rawSeq_centersOver_congr {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] {S T : ChartSetup k Y pY} (e : S = T)
    (hS : S.IsExtractionBlowup) (hT : T.IsExtractionBlowup) (Z : Set ↥Y)
    (h : (S.rawSeq hS).CentersOver Z) : (T.rawSeq hT).CentersOver Z := by
  subst e
  exact h

private theorem quasiCompact_of_embeddingDatum {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (D : EmbeddingDatum k Y pY) :
    AlgebraicGeometry.QuasiCompact pY := by
  rw [← D.comp_eq]
  infer_instance

theorem aliveCenter_eq_top_of_smooth
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY) (t : ℕ)
    (ht : t < (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len) :
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef9 t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact pY := quasiCompact_of_embeddingDatum D
  have hiso := Isolation.chartSetupIsolated_toChartSetup Isolation.vanishingGeomInput hres hB hrad
    (Isolation.chartIsolationInputs_reducedVanishing (kollarPrincipalizationOf hres hrad)) k Y pY D
  have hle : t ≤ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len := le_of_lt ht
  have hnoe : NoetherianSpace
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 t) :=
    ChartSetup.isolationField2 _
      (ChartSetup.isNoetherian_level (D.toChartSetup (kollarPrincipalizationOf hres hrad))) t hle
  have hopen : IsOpen ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).frozenLocus t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := ChartSetup.support_aliveCenter_subset_preimage
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)) t hy
  have h2 : y ∈ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).frozenLocus t :=
    Isolation.mem_frozenLocus_of_mem_support_ambientCenter hres hB hrad D hsm t ht y h1
  have h3 := ChartSetup.resolution_lemma65
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)) t hnoe hopen hy
  rw [ChartSetup.frozenCompl_coe, ChartSetup.frozenClosed_coe] at h3
  exact h3 h2

theorem chartRawSeq_center_eq_top_of_smooth
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY)
    (hbl : (D.toChartSetup (kollarPrincipalizationOf hres hrad)).IsExtractionBlowup) (t : ℕ)
    (ht : t < (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len) :
    ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).rawSeq hbl).center t = ⊤ := by
  rw [ChartSetup.rawSeq_center, ChartSetup.totalCenter_eq,
    aliveCenter_eq_top_of_smooth hres hB hrad D hsm t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem prunedLength_eq_zero_of_smooth
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (D : EmbeddingDatum k Y pY)
    (hsm : AlgebraicGeometry.Smooth pY)
    (hbl : (D.toChartSetup (kollarPrincipalizationOf hres hrad)).IsExtractionBlowup) :
    ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).rawSeq hbl).prunedLength = 0 := by
  by_contra hne
  have h0 : 0 < ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).rawSeq hbl).prunedLength :=
    Nat.pos_of_ne_zero hne
  have h1 := BlowupSeq.retained_lt_length _ h0
  have h2 := BlowupSeq.center_ne_top_of_lt_prunedLength _ h0
  rw [ChartSetup.rawSeq_length] at h1
  exact h2 (chartRawSeq_center_eq_top_of_smooth hres hB hrad D hsm hbl _ h1)

private theorem centersOver_embeddedRule
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    (hA : IsPrincAlg (kollarPrincipalizationOf hres hrad))
    (hw : ChartExtractionWorks (kollarPrincipalizationOf hres hrad))
    (hsncSm : DescentDef2.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.LocallyOfFinitePresentation pY]
    (D : EmbeddingDatum k Y pY) :
    (embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).CentersOver
      (↑(singularLocus pY) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus pY) : Set ↥Y) := by
    by_contra h
    exact hns ((mem_singularLocus_iff pY _).mpr h)
  obtain ⟨W, hWopen, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus pY).isOpen
  have hWy :
      D.emb
        ((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i x)
        ∈ W := by
    have h2 :
        (embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', hU'mem, hxU', hU'le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.ambient)
      (show D.emb
          ((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i x)
          ∈ (⟨W, hWopen⟩ : D.ambient.Opens) from hWy)
  obtain ⟨r, hr⟩ := hU'mem
  have hyV : (embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i x ∈
      D.emb ⁻¹ᵁ D.ambient.basicOpen r := by
    have h3 :
        D.emb
          ((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i x)
          ∈ D.ambient.basicOpen r := by
      rw [hr]; exact hxU'
    exact h3
  have hVle : (D.emb ⁻¹ᵁ D.ambient.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus pY := by
    intro z hz
    have h3 : D.emb z ∈ D.ambient.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := hU'le h3
    rw [hW] at h5
    exact h5
  have hVaff : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.ambient.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.ambient).basicOpen r).preimage D.emb
  have hsmV : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι ≫ pY) :=
    smooth_ι_comp_of_le_smoothLocus pY _ hVle
  have hqcV : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι ≫ pY) :=
    inferInstance
  have hlen0 : (embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k
      (D.emb ⁻¹ᵁ D.ambient.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι ≫ pY) (restrictDatum D hsncSm r)).length = 0 := by
    rw [embeddedRuleOfPrinc_apply, prunedSeq_eq, BlowupSeq.prune_length]
    exact prunedLength_eq_zero_of_smooth hres hB hrad (restrictDatum D hsncSm r) hsmV _
  have hps := pullbackSeq_of_smooth_hyp (kollarPrincipalizationOf hres hrad) hA hw k Y
      (D.emb ⁻¹ᵁ D.ambient.basicOpen r).toScheme pY
      ((D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι ≫ pY) D (restrictDatum D hsncSm r)
      (D.ambient.basicOpen r).ι (smooth_opens_ι (D.ambient.basicOpen r))
      (D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.ambient.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, h6, h7⟩ := hps
  have hmemrange :
      (embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', hx'eq⟩ := hmemrange
  obtain ⟨z, hz1, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι)
      (g := (embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i)
      x' x hx'eq
  have hex : ∃ w, w ∈
      (((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι
          ((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι
            ((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap
              i))).support) : Set _) := by
      rw [Hironaka.support_comap]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient.basicOpen r).ι
          ((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).structMap i)) z
          ∈ (↑((embeddedRuleOfPrinc (kollarPrincipalizationOf hres hrad) hw k Y pY D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem chartRawSeq_centersOver_singularLocus
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    (hA : IsPrincAlg (kollarPrincipalizationOf hres hrad))
    (hw : ChartExtractionWorks (kollarPrincipalizationOf hres hrad))
    (hsncSm : DescentDef2.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.LocallyOfFinitePresentation pY]
    (D : EmbeddingDatum k Y pY)
    (hbl : (D.toChartSetup (kollarPrincipalizationOf hres hrad)).IsExtractionBlowup) :
    ((D.toChartSetup (kollarPrincipalizationOf hres hrad)).rawSeq hbl).CentersOver
      (↑(singularLocus pY) : Set ↥Y) := by
  apply centersOver_of_prune
  have h := centersOver_embeddedRule hres hB hrad hA hw hsncSm D
  rw [embeddedRuleOfPrinc_apply] at h
  exact h

theorem affineCentersOverSing_kollarPrincipalization :
    AffineCentersOverSing.{u} kollarPrincipalization affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth extractionWorks_kollarPrincipalization := by
  intro k _ _ Y pY _ _ _ _
  unfold Hironaka.ExtractSetup.CentersOverSing
  have hbl0 :
      ((affineSpaceChart affineEmbedsInAffineSpace resolution_lemma35 affineSpaceIsSmooth
          k Y pY).toChartSetup kollarPrincipalization).IsExtractionBlowup :=
    chartExtractionWorks_kollarPrincipalization k Y pY _
  have key := chartRawSeq_centersOver_singularLocus blowupRestrictsToClosedSubscheme
    kollarRules_correct radicalCenterProp
    (isPrincAlg_kollarPrincipalizationOf blowupRestrictsToClosedSubscheme kollarRules_correct
      radicalCenterProp
      (closedEmbeddingCompat (kollarRules blowupRestrictsToClosedSubscheme) kollarRules_correct))
    chartExtractionWorks_kollarPrincipalization descent_lemma16
    (affineSpaceChart affineEmbedsInAffineSpace resolution_lemma35 affineSpaceIsSmooth
      k Y pY) hbl0
  rw [← ExtractSetup.toChartSetup_rawSeq]
  exact rawSeq_centersOver_congr
    (affineSpaceChart_toChartSetup kollarPrincipalization affineEmbedsInAffineSpace
      resolution_lemma35 affineSpaceIsSmooth k Y pY) hbl0 _ _ key

end Hironaka
