import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Descent.IdealSheafFlatDescent
import Gln.AlgebraicGeometry.Resolution.ForMathlib.AffineOpens
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.ClosedEmbeddingBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.StrictTransformClosedImmersion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

abbrev rawTriple (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) : MarkedTriple.{u} :=
  { base := k, scheme := Y, structMap := q, ideal := J, mult := 1, boundary := [] }

@[simp] theorem rawTriple_scheme (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (rawTriple k Y q J).scheme = Y := rfl

@[simp] theorem rawTriple_structMap (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (rawTriple k Y q J).structMap = q := rfl

@[simp] theorem rawTriple_ideal (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (rawTriple k Y q J).ideal = J := rfl

def HasLocalEtaleCharts {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ x : X', ∃ (W : X'.Opens) (_ : x ∈ W) (n : ℕ), Nonempty (EtaleChart p W n)

private theorem ofIdealTop_mono {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop J := by
  intro U
  exact Ideal.map_mono h

theorem EtaleChart.coordIdeal_mono {Y : Scheme.{u}} {k : Type u} [Field k]
    {p : Y ⟶ Spec (CommRingCat.of k)} {U : Y.Opens} {m : ℕ} (ch : EtaleChart p U m)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    ch.coordIdeal S ≤ ch.coordIdeal S' := by
  simp only [EtaleChart.coordIdeal_eq, coordSubspaceIdeal_eq]
  apply Scheme.IdealSheafData.comap_mono
  apply ofIdealTop_mono
  apply Ideal.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.mpr (h (Finset.mem_coe.mp hi)), rfl⟩

private theorem coe_support_ker_eq_range {X X' : Scheme.{u}} (τ : X ⟶ X') [IsClosedImmersion τ] :
    (↑(Scheme.Hom.ker τ).support : Set X') = Set.range τ.base := by
  have h1 : ∀ z, ((Hironaka.kerSubschemeIso τ).hom ≫ τ).base z
      = (Scheme.Hom.ker τ).subschemeι.base z := by
    intro z
    rw [Hironaka.kerSubschemeIso_hom_comp τ]
  have h2 : ∀ x, ((Hironaka.kerSubschemeIso τ).inv ≫ (Scheme.Hom.ker τ).subschemeι).base x
      = τ.base x := by
    intro x
    rw [Hironaka.kerSubschemeIso_inv_comp τ]
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(Hironaka.kerSubschemeIso τ).hom.base z, h1 z⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨(Hironaka.kerSubschemeIso τ).inv.base x, h2 x⟩

theorem restrictIdeal_ker_eq_top_of_not_mem {X X' : Scheme.{u}} (τ : X ⟶ X')
    [IsClosedImmersion τ] (U : X'.Opens) (h : ∀ x : X, τ.base x ∉ U) :
    restrictIdeal τ.ker U = ⊤ := by
  rw [restrictIdeal_eq, Scheme.IdealSheafData.eq_top_iff_support_eq_empty, support_comap_eq,
    coe_support_ker_eq_range τ]
  refine Set.subset_empty_iff.mp ?_
  rintro y ⟨x, hx⟩
  refine absurd ?_ (h x)
  rw [hx]
  exact y.2

structure AdaptedChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Type u where
  opens : X'.Opens
  isAffine : IsAffineOpen opens
  coordCount : ℕ
  chart : EtaleChart p opens coordCount
  idxSet : Finset (Fin coordCount)
  card_idxSet : idxSet.card = c
  coord : Fin coordCount
  coord_mem : coord ∈ idxSet
  restrictIdeal_ker : restrictIdeal τ.ker opens = chart.coordIdeal idxSet

private theorem coordIdeal_restrict {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (ch : EtaleChart p U m)
    (h : V ≤ U) (S : Finset (Fin m)) :
    (ch.restrict h).coordIdeal S = (ch.coordIdeal S).comap (X.homOfLE h) := by
  simp only [EtaleChart.coordIdeal_eq, EtaleChart.restrict_map]
  rw [Scheme.IdealSheafData.comap_comp]

theorem exists_adaptedChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) (hc : 1 ≤ c)
    (hcodim : HasConstantCodim p τ c) :
    ∀ x : X, ∃ A : AdaptedChart p τ c, τ.base x ∈ A.opens := by
  intro x
  obtain ⟨U, hxU, m, ch, S, hcard, hker⟩ := hcodim x
  obtain ⟨V, hxV, hVU⟩ := AlgebraicGeometry.Scheme.exists_affineOpens_mem_le hxU
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := hSne
  refine ⟨⟨(V : X'.Opens), V.2, m, ch.restrict hVU, S, hcard, j, hj, ?_⟩, hxV⟩
  rw [restrictIdeal_eq_comap_homOfLE_restrictIdeal (Scheme.Hom.ker τ) hVU, hker,
    coordIdeal_restrict ch hVU S]

structure FarPiece {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') : Type u where
  opens : X'.Opens
  isAffine : IsAffineOpen opens
  coordCount : ℕ
  chart : EtaleChart p opens coordCount
  not_mem : ∀ x : X, τ.base x ∉ opens

theorem exists_farPiece {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') [IsClosedImmersion τ]
    (hcharts : HasLocalEtaleCharts p) (y : X') (hy : ∀ x : X, τ.base x ≠ y) :
    ∃ F : FarPiece p τ, y ∈ F.opens := by
  obtain ⟨W, hyW, n, ⟨ch⟩⟩ := hcharts y
  have hclosed : IsClosed (Set.range τ.base) := by
    rw [← coe_support_ker_eq_range τ]
    exact (Scheme.Hom.ker τ).support.2
  have hopen : IsOpen ((W : Set X') ∩ (Set.range τ.base)ᶜ) :=
    W.isOpen.inter hclosed.isOpen_compl
  have hynot : y ∉ Set.range τ.base := by
    rintro ⟨x, hx⟩
    exact hy x hx
  set O : X'.Opens := ⟨(W : Set X') ∩ (Set.range τ.base)ᶜ, hopen⟩
  have hyO : y ∈ O := Set.mem_inter hyW hynot
  obtain ⟨U, hyU, hUO⟩ := AlgebraicGeometry.Scheme.exists_affineOpens_mem_le hyO
  have hUW : (U : X'.Opens) ≤ W := by
    intro z hz
    exact (hUO hz).1
  refine ⟨⟨(U : X'.Opens), U.2, n, ch.restrict hUW, ?_⟩, hyU⟩
  intro x hx
  exact (hUO hx).2 ⟨x, rfl⟩

def coverOpens {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedChart p τ c) (B : β → FarPiece p τ) : α ⊕ β → X'.Opens
  | Sum.inl a => (A a).opens
  | Sum.inr b => (B b).opens

@[simp] theorem coverOpens_inl {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedChart p τ c) (B : β → FarPiece p τ) (a : α) :
    coverOpens A B (Sum.inl a) = (A a).opens := rfl

@[simp] theorem coverOpens_inr {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedChart p τ c) (B : β → FarPiece p τ) (b : β) :
    coverOpens A B (Sum.inr b) = (B b).opens := rfl

def coverHypersurface {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedChart p τ c) (B : β → FarPiece p τ) :
    (i : α ⊕ β) → (coverOpens A B i).toScheme.IdealSheafData
  | Sum.inl a => (A a).chart.coordIdeal {(A a).coord}
  | Sum.inr _ => ⊤

theorem coverHypersurface_inl {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedChart p τ c) (B : β → FarPiece p τ) (a : α) :
    coverHypersurface A B (Sum.inl a) = (A a).chart.coordIdeal {(A a).coord} := rfl

theorem coverHypersurface_inr {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → AdaptedChart p τ c) (B : β → FarPiece p τ) (b : β) :
    coverHypersurface A B (Sum.inr b) = ⊤ := rfl

structure CoverDatum {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (I : X.IdealSheafData) (c : ℕ) :
    Type (u + 1) where
  toCoverData : MaxContactBody.CoverData (rawTriple k X' p (imageIdeal τ I))
  covers : iSup toCoverData.opens = ⊤
  isAffine : ∀ i : toCoverData.idx, IsAffineOpen (toCoverData.opens i)
  hasChart : ∀ i : toCoverData.idx, ∃ n : ℕ,
    Nonempty (EtaleChart p (toCoverData.opens i) n)
  hypersurface : ∀ i : toCoverData.idx, toCoverData.localIdeal i = ⊤ ∨
    ∃ (n : ℕ) (ch : EtaleChart p (toCoverData.opens i) n) (j : Fin n),
      toCoverData.localIdeal i = ch.coordIdeal {j}
  adapted : ∀ i : toCoverData.idx,
    (toCoverData.localIdeal i = ⊤ ∧ ∀ x : X, τ.base x ∉ toCoverData.opens i) ∨
    ∃ (n : ℕ) (ch : EtaleChart p (toCoverData.opens i) n) (S : Finset (Fin n)) (j : Fin n),
      S.card = c ∧ j ∈ S ∧
        restrictIdeal τ.ker (toCoverData.opens i) = ch.coordIdeal S ∧
        toCoverData.localIdeal i = ch.coordIdeal {j}

theorem nonempty_coverDatum {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : HasConstantCodim p τ c) (hcharts : HasLocalEtaleCharts p) :
    Nonempty (CoverDatum p τ I c) := by
  classical
  have hSpec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of k))) := by
    have h := (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of k))).isCompact
    rwa [TopologicalSpace.Opens.coe_top] at h
  have hX'c : IsCompact (Set.univ : Set ↥X') := by
    have h := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ hSpec
    rwa [Set.preimage_univ] at h
  have hcover : ∀ y : ↥X', ∃ q : AdaptedChart p τ c ⊕ FarPiece p τ,
      y ∈ coverOpens (fun a : AdaptedChart p τ c => a) (fun b : FarPiece p τ => b) q := by
    intro y
    by_cases hy : ∃ x : ↥X, τ.base x = y
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨A, hA⟩ := exists_adaptedChart p τ c hc hcodim x
      refine ⟨Sum.inl A, ?_⟩
      rw [← hx]
      exact hA
    · push Not at hy
      obtain ⟨F, hF⟩ := exists_farPiece p τ hcharts y hy
      exact ⟨Sum.inr F, hF⟩
  have hsub : (Set.univ : Set ↥X') ⊆
      ⋃ q : AdaptedChart p τ c ⊕ FarPiece p τ,
        ((coverOpens (fun a : AdaptedChart p τ c => a) (fun b : FarPiece p τ => b) q :
          X'.Opens) : Set ↥X') := by
    intro y _
    obtain ⟨q, hq⟩ := hcover y
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht⟩ := hX'c.elim_finite_subcover
    (fun q : AdaptedChart p τ c ⊕ FarPiece p τ =>
      ((coverOpens (fun a : AdaptedChart p τ c => a) (fun b : FarPiece p τ => b) q :
        X'.Opens) : Set ↥X'))
    (fun q => (coverOpens (fun a : AdaptedChart p τ c => a) (fun b : FarPiece p τ => b) q).isOpen)
    hsub
  refine ⟨⟨⟨{ q : AdaptedChart p τ c ⊕ FarPiece p τ // q ∈ t }, inferInstance,
    fun q => coverOpens (fun a : AdaptedChart p τ c => a) (fun b : FarPiece p τ => b) q.1,
    fun q => coverHypersurface (fun a : AdaptedChart p τ c => a)
      (fun b : FarPiece p τ => b) q.1⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hqt, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨q, hqt⟩, hq⟩
  · rintro ⟨A | F, _⟩
    · exact A.isAffine
    · exact F.isAffine
  · rintro ⟨A | F, _⟩
    · exact ⟨A.coordCount, ⟨A.chart⟩⟩
    · exact ⟨F.coordCount, ⟨F.chart⟩⟩
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.coordCount, A.chart, A.coord, rfl⟩
    · exact Or.inl rfl
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.coordCount, A.chart, A.idxSet, A.coord, A.card_idxSet, A.coord_mem,
        A.restrictIdeal_ker, rfl⟩
    · exact Or.inl ⟨rfl, F.not_mem⟩

def chosenCoverDatum {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : HasConstantCodim p τ c) (hcharts : HasLocalEtaleCharts p) :
    CoverDatum p τ I c :=
  (nonempty_coverDatum p τ I c hc hcodim hcharts).some

namespace CoverDatum

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev proj (C : CoverDatum p τ I c) : C.toCoverData.total ⟶ X' :=
  C.toCoverData.totalMap

@[simp] theorem proj_eq (C : CoverDatum p τ I c) :
    C.proj = C.toCoverData.totalMap := rfl

theorem isAffine_total (C : CoverDatum p τ I c) : IsAffine C.toCoverData.total :=
  MaxContactBody.CoverData.isAffine_total C.toCoverData C.isAffine

instance instIsAffineTotal (C : CoverDatum p τ I c) : IsAffine C.toCoverData.total :=
  C.isAffine_total

theorem quasiCompact_proj_comp (C : CoverDatum p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  MaxContactBody.CoverData.quasiCompact_totalMap_comp C.toCoverData C.isAffine

instance instQuasiCompactProjComp (C : CoverDatum p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  C.quasiCompact_proj_comp

theorem smooth_proj_comp (C : CoverDatum p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) := by
  have h : AlgebraicGeometry.Smooth C.toCoverData.totalMap :=
    MaxContactBody.CoverData.smooth_totalMap C.toCoverData
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) C.toCoverData.totalMap p h
    inferInstance

instance instSmoothProjComp (C : CoverDatum p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) :=
  C.smooth_proj_comp

theorem locallyOfFiniteType_proj_comp (C : CoverDatum p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := by
  have h1 : AlgebraicGeometry.LocallyOfFiniteType C.proj :=
    MaxContactBody.CoverData.locallyOfFiniteType_totalMap C.toCoverData
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.LocallyOfFiniteType) C.proj p h1
    inferInstance

instance instLocallyOfFiniteTypeProjComp (C : CoverDatum p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) :=
  C.locallyOfFiniteType_proj_comp

theorem isSmoothDivisor_glueIdeal (C : CoverDatum p τ I c) :
    IsSmoothDivisor (C.proj ≫ p) C.toCoverData.glueIdeal :=
  MaxContactBody.CoverData.isSmoothDivisor_glueIdeal C.toCoverData C.hypersurface C.hasChart

theorem surjective_proj (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Surjective C.proj :=
  MaxContactBody.CoverData.surjective_totalMap C.toCoverData C.covers

abbrev starFiber (C : CoverDatum p τ I c) : Scheme.{u} :=
  Limits.pullback τ C.proj

abbrev starEmb (C : CoverDatum p τ I c) : C.starFiber ⟶ C.toCoverData.total :=
  Limits.pullback.snd τ C.proj

abbrev starToBase (C : CoverDatum p τ I c) : C.starFiber ⟶ X :=
  Limits.pullback.fst τ C.proj

theorem isPullback_star (C : CoverDatum p τ I c) :
    IsPullback C.starToBase C.starEmb τ C.proj :=
  IsPullback.of_hasPullback τ C.proj

theorem isClosedImmersion_starEmb (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.starEmb := by
  have h : IsClosedImmersion τ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.IsClosedImmersion) C.isPullback_star h

instance instIsClosedImmersionStarEmb (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.starEmb :=
  C.isClosedImmersion_starEmb

theorem flat_starToBase (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Flat C.starToBase := by
  have h : AlgebraicGeometry.Flat C.proj :=
    MaxContactBody.CoverData.flat_totalMap C.toCoverData
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) C.isPullback_star.flip h

instance instFlatStarToBase (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Flat C.starToBase :=
  C.flat_starToBase

theorem smooth_starToBase (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Smooth C.starToBase := by
  have h : AlgebraicGeometry.Smooth C.proj :=
    MaxContactBody.CoverData.smooth_totalMap C.toCoverData
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) C.isPullback_star.flip h

instance instSmoothStarToBase (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Smooth C.starToBase :=
  C.smooth_starToBase

theorem surjective_starToBase (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Surjective C.starToBase := by
  have h : AlgebraicGeometry.Surjective C.proj := C.surjective_proj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) C.isPullback_star.flip h

instance instSurjectiveStarToBase (C : CoverDatum p τ I c) :
    AlgebraicGeometry.Surjective C.starToBase :=
  C.surjective_starToBase

theorem ker_starEmb (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.starEmb = τ.ker.comap C.proj := by
  have hq : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hq' : AlgebraicGeometry.QuasiCompact C.starEmb :=
    quasiCompact_of_isPullback C.isPullback_star
  have hf : AlgebraicGeometry.Flat C.proj :=
    MaxContactBody.CoverData.flat_totalMap C.toCoverData
  exact ker_eq_comap_ker_of_isPullback C.isPullback_star

theorem exists_starFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    ∃ f : C.starFiber ⟶ C.toCoverData.glueIdeal.subscheme,
      f ≫ C.toCoverData.glueIdeal.subschemeι = C.starEmb := by
  have hle : C.toCoverData.glueIdeal ≤ Scheme.Hom.ker C.starEmb := by
    have hker : Scheme.Hom.ker C.starEmb
        = (Scheme.Hom.ker τ).comap C.toCoverData.totalMap := C.ker_starEmb
    rw [hker]
    refine MaxContactBody.CoverData.le_of_comap_summandι_le C.toCoverData ?_
    intro i
    have e1 : C.toCoverData.glueIdeal.comap (C.toCoverData.summandι i)
        = C.toCoverData.localIdeal i :=
      MaxContactBody.CoverData.comap_glueIdeal_summandι C.toCoverData i
    have e2 : ((Scheme.Hom.ker τ).comap C.toCoverData.totalMap).comap
          (C.toCoverData.summandι i)
        = restrictIdeal (Scheme.Hom.ker τ) (C.toCoverData.opens i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        MaxContactBody.CoverData.summandι_comp_totalMap, restrictIdeal_eq]
    rw [e1, e2]
    rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, hjS, hrestrict, hloc⟩
    · exact le_of_eq (htop.trans (restrictIdeal_ker_eq_top_of_not_mem τ _ hnot).symm)
    · rw [hloc, hrestrict]
      exact ch.coordIdeal_mono (Finset.singleton_subset_iff.mpr hjS)
  have hle' : Scheme.Hom.ker C.toCoverData.glueIdeal.subschemeι
      ≤ Scheme.Hom.ker C.starEmb := by
    rwa [Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨IsClosedImmersion.lift C.toCoverData.glueIdeal.subschemeι C.starEmb hle',
    IsClosedImmersion.lift_fac C.toCoverData.glueIdeal.subschemeι C.starEmb hle'⟩

def starFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    C.starFiber ⟶ C.toCoverData.glueIdeal.subscheme :=
  (C.exists_starFactor).choose

theorem starFactor_comp (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    C.starFactor ≫ C.toCoverData.glueIdeal.subschemeι = C.starEmb :=
  (C.exists_starFactor).choose_spec

theorem starFactor_comp_assoc (C : CoverDatum p τ I c) [IsClosedImmersion τ]
    {Z : Scheme.{u}} (h : C.toCoverData.total ⟶ Z) :
    C.starFactor ≫ C.toCoverData.glueIdeal.subschemeι ≫ h = C.starEmb ≫ h := by
  rw [← Category.assoc, C.starFactor_comp]

private theorem isClosedImmersion_starFactor_comp (C : CoverDatum p τ I c)
    [IsClosedImmersion τ] :
    IsClosedImmersion (C.starFactor ≫ C.toCoverData.glueIdeal.subschemeι) := by
  rw [C.starFactor_comp]
  infer_instance

theorem isClosedImmersion_starFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.starFactor := by
  have := isClosedImmersion_starFactor_comp C
  exact AlgebraicGeometry.IsClosedImmersion.of_comp C.starFactor
    C.toCoverData.glueIdeal.subschemeι

instance instIsClosedImmersionStarFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.starFactor :=
  C.isClosedImmersion_starFactor

def starIdeal (C : CoverDatum p τ I c) : C.toCoverData.total.IdealSheafData :=
  (imageIdeal τ I).comap C.proj

theorem starIdeal_eq (C : CoverDatum p τ I c) :
    C.starIdeal = (imageIdeal τ I).comap C.proj := rfl

def contactIdeal (C : CoverDatum p τ I c) :
    C.toCoverData.glueIdeal.subscheme.IdealSheafData :=
  C.starIdeal.comap C.toCoverData.glueIdeal.subschemeι

theorem contactIdeal_eq (C : CoverDatum p τ I c) :
    C.contactIdeal = C.starIdeal.comap C.toCoverData.glueIdeal.subschemeι := rfl

private theorem localIdeal_le_restrictIdeal_ker (C : CoverDatum p τ I c) [IsClosedImmersion τ]
    (i : C.toCoverData.idx) :
    C.toCoverData.localIdeal i ≤ restrictIdeal (Scheme.Hom.ker τ) (C.toCoverData.opens i) := by
  rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, hjS, hker, hloc⟩
  · have h1 := restrictIdeal_ker_eq_top_of_not_mem τ (C.toCoverData.opens i) hnot
    rw [htop]
    exact h1.ge
  · rw [hloc, hker]
    exact ch.coordIdeal_mono (Finset.singleton_subset_iff.mpr hjS)

private theorem glueIdeal_le_comap_ker (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    C.toCoverData.glueIdeal ≤ (Scheme.Hom.ker τ).comap C.toCoverData.totalMap := by
  refine MaxContactBody.CoverData.le_of_comap_summandι_le C.toCoverData ?_
  intro i
  rw [MaxContactBody.CoverData.comap_glueIdeal_summandι,
    ← Scheme.IdealSheafData.comap_comp,
    MaxContactBody.CoverData.summandι_comp_totalMap]
  exact localIdeal_le_restrictIdeal_ker C i

theorem starIdeal_eq_imageIdeal_contactIdeal (C : CoverDatum p τ I c)
    [IsClosedImmersion τ] :
    C.starIdeal = imageIdeal C.toCoverData.glueIdeal.subschemeι C.contactIdeal := by
  have hG : Scheme.Hom.ker C.toCoverData.glueIdeal.subschemeι = C.toCoverData.glueIdeal := by
    simp
  have hle : Scheme.Hom.ker C.toCoverData.glueIdeal.subschemeι ≤ C.starIdeal := by
    rw [hG, C.starIdeal_eq]
    exact le_trans (glueIdeal_le_comap_ker C)
      (Scheme.IdealSheafData.comap_mono C.proj (ker_le_map_idealSheaf τ I))
  have h2 := ker_subschemeι_comp_eq_of_ker_le C.toCoverData.glueIdeal.subschemeι C.starIdeal hle
    C.contactIdeal C.contactIdeal_eq
  exact h2.symm

theorem contactIdeal_eq_imageIdeal_starFactor (C : CoverDatum p τ I c)
    [IsClosedImmersion τ] :
    C.contactIdeal = imageIdeal C.starFactor (I.comap C.starToBase) := by
  have hqc : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hflat : AlgebraicGeometry.Flat C.proj :=
    MaxContactBody.CoverData.flat_totalMap C.toCoverData
  have h1 : (imageIdeal τ I).comap C.proj
      = imageIdeal C.starEmb (I.comap C.starToBase) :=
    comap_map_of_isPullback C.isPullback_star I
  have h2 : imageIdeal C.starEmb (I.comap C.starToBase)
      = imageIdeal C.toCoverData.glueIdeal.subschemeι
          (imageIdeal C.starFactor (I.comap C.starToBase)) := by
    have h := Scheme.IdealSheafData.map_comp (I.comap C.starToBase) C.starFactor
      C.toCoverData.glueIdeal.subschemeι
    rw [C.starFactor_comp] at h
    exact h
  have h3 : (imageIdeal C.toCoverData.glueIdeal.subschemeι
        (imageIdeal C.starFactor (I.comap C.starToBase))).comap
        C.toCoverData.glueIdeal.subschemeι
      = imageIdeal C.starFactor (I.comap C.starToBase) :=
    comap_pushforward_of_isClosedImmersion
      C.toCoverData.glueIdeal.subschemeι (imageIdeal C.starFactor (I.comap C.starToBase))
  rw [C.contactIdeal_eq, C.starIdeal_eq, h1, h2, h3]

end CoverDatum

end Hironaka

end
