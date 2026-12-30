import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.MaximalContact.MaxContact
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimFinite
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.ChartMapProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace StarCover

private theorem isOpenImmersion_fst_of_isPullback
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem isOpenImmersionAtSource_of_isPullback {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : MaxContactFunctor.IsOpenImmersionAtSource g) :
    MaxContactFunctor.IsOpenImmersionAtSource fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, isOpenImmersion_fst_of_isPullback
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev coverPiece (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) : Scheme.{u} :=
  (((MaxContactStep.coverData T hv).opens i : T.scheme.Opens) : Scheme.{u})

abbrev starι (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    coverPiece T hv i ⟶ (MaxContactStep.coverTriple T hv).scheme :=
  Sigma.ι (fun j : (MaxContactStep.coverData T hv).idx =>
    (((MaxContactStep.coverData T hv).opens j : T.scheme.Opens) : Scheme.{u})) i

theorem isOpenImmersion_starι (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    IsOpenImmersion (starι T hv i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (MaxContactStep.coverData T hv).idx =>
      (((MaxContactStep.coverData T hv).opens j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance instIsOpenImmersionStarι (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    IsOpenImmersion (starι T hv i) :=
  isOpenImmersion_starι T hv i

abbrev starOpen (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    (MaxContactStep.coverTriple T hv).scheme.Opens :=
  (starι T hv i).opensRange

abbrev starPiece (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) : Scheme.{u} :=
  ((starOpen T hv i : (MaxContactStep.coverTriple T hv).scheme.Opens) : Scheme.{u})

theorem range_starι (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    Set.range (starι T hv i).base = Set.range (starOpen T hv i).ι.base :=
  ((starOpen T hv i).range_ι).symm

def starIso (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    coverPiece T hv i ≅ starPiece T hv i :=
  IsOpenImmersion.isoOfRangeEq (starι T hv i) (starOpen T hv i).ι (range_starι T hv i)

theorem starIso_hom_ι (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    (starIso T hv i).hom ≫ (starOpen T hv i).ι = starι T hv i :=
  IsOpenImmersion.lift_fac (starOpen T hv i).ι (starι T hv i)
    (le_of_eq (range_starι T hv i))

theorem exists_mem_starOpen (T : MarkedTriple.{u}) (hv : T.Valid)
    (x : ↥(MaxContactStep.coverTriple T hv).scheme) :
    ∃ i : (MaxContactStep.coverData T hv).idx, x ∈ starOpen T hv i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (MaxContactStep.coverData T hv).idx =>
      (((MaxContactStep.coverData T hv).opens j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (MaxContactStep.coverData T hv).idx =>
    (((MaxContactStep.coverData T hv).opens j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem starIso_inv_comp_starι (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    (starIso T hv i).inv ≫ starι T hv i = (starOpen T hv i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem starι_comp_coverMap (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    starι T hv i ≫ MaxContactStep.coverMap T hv =
      ((MaxContactStep.coverData T hv).opens i).ι := by
  rw [MaxContactStep.coverMap_eq]
  exact sigmaι_opensCoprodDesc T.scheme (MaxContactStep.coverData T hv).opens i

theorem starOpen_ι_comp_coverMap (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    (starOpen T hv i).ι ≫ MaxContactStep.coverMap T hv =
      (starIso T hv i).inv ≫ ((MaxContactStep.coverData T hv).opens i).ι := by
  have h := starIso_inv_comp_starι T hv i
  calc (starOpen T hv i).ι ≫ MaxContactStep.coverMap T hv
      = ((starIso T hv i).inv ≫ starι T hv i) ≫ MaxContactStep.coverMap T hv := by rw [h]
    _ = (starIso T hv i).inv ≫ (starι T hv i ≫ MaxContactStep.coverMap T hv) :=
        Category.assoc _ _ _
    _ = (starIso T hv i).inv ≫ ((MaxContactStep.coverData T hv).opens i).ι := by
        rw [starι_comp_coverMap T hv i]

theorem restrictIdeal_starOpen (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx)
    (J : (MaxContactStep.coverTriple T hv).scheme.IdealSheafData) :
    restrictIdeal J (starOpen T hv i) = (J.comap (starι T hv i)).comap (starIso T hv i).inv := by
  simp only [restrictIdeal_eq, ← starIso_inv_comp_starι T hv i,
    Scheme.IdealSheafData.comap_comp]

theorem isOpenImmersionAtSource_coverMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    MaxContactFunctor.IsOpenImmersionAtSource (MaxContactStep.coverMap T hv) := by
  intro x
  obtain ⟨i, hxi⟩ := exists_mem_starOpen T hv x
  have hψ : IsOpenImmersion ((starOpen T hv i).ι ≫ MaxContactStep.coverMap T hv) := by
    rw [starOpen_ι_comp_coverMap T hv i]
    infer_instance
  refine ⟨starOpen T hv i, hxi, ?_⟩
  exact hψ

private theorem starChart_comp_struct (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) {n : ℕ}
    (c : EtaleChart T.structMap ((MaxContactStep.coverData T hv).opens i) n) :
    ((starIso T hv i).inv ≫ c.map) ≫ affineSpaceStruct T.base n =
      (starOpen T hv i).ι ≫ (MaxContactStep.coverMap T hv ≫ T.structMap) := by
  have h1 : c.map ≫ affineSpaceStruct T.base n =
      ((MaxContactStep.coverData T hv).opens i).ι ≫ T.structMap := c.comp_struct
  have h2 := starOpen_ι_comp_coverMap T hv i
  calc ((starIso T hv i).inv ≫ c.map) ≫ affineSpaceStruct T.base n
      = (starIso T hv i).inv ≫ (c.map ≫ affineSpaceStruct T.base n) := Category.assoc _ _ _
    _ = (starIso T hv i).inv ≫ (((MaxContactStep.coverData T hv).opens i).ι ≫ T.structMap) := by
        rw [h1]
    _ = ((starIso T hv i).inv ≫ ((MaxContactStep.coverData T hv).opens i).ι) ≫ T.structMap :=
        (Category.assoc _ _ _).symm
    _ = ((starOpen T hv i).ι ≫ MaxContactStep.coverMap T hv) ≫ T.structMap := by rw [h2]
    _ = (starOpen T hv i).ι ≫ (MaxContactStep.coverMap T hv ≫ T.structMap) :=
        Category.assoc _ _ _

private theorem starChart_isEtale (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) {n : ℕ}
    (c : EtaleChart T.structMap ((MaxContactStep.coverData T hv).opens i) n) :
    AlgebraicGeometry.Etale ((starIso T hv i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.isEtale
  have : IsIso (starIso T hv i).inv := inferInstance
  have : IsOpenImmersion (starIso T hv i).inv := inferInstance
  have : AlgebraicGeometry.Etale (starIso T hv i).inv := inferInstance
  infer_instance

def starChart (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) {n : ℕ}
    (c : EtaleChart T.structMap ((MaxContactStep.coverData T hv).opens i) n) :
    EtaleChart (MaxContactStep.coverMap T hv ≫ T.structMap) (starOpen T hv i) n where
  map := (starIso T hv i).inv ≫ c.map
  comp_struct := starChart_comp_struct T hv i c
  isEtale := starChart_isEtale T hv i c

theorem starChart_coordIdeal (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) {n : ℕ}
    (c : EtaleChart T.structMap ((MaxContactStep.coverData T hv).opens i) n)
    (S : Finset (Fin n)) :
    (starChart T hv i c).coordIdeal S = (c.coordIdeal S).comap (starIso T hv i).inv := by
  have key : (coordSubspaceIdeal T.base n S).comap ((starIso T hv i).inv ≫ c.map)
      = ((coordSubspaceIdeal T.base n S).comap c.map).comap (starIso T hv i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (starChart T hv i c).coordIdeal S
      = (coordSubspaceIdeal T.base n S).comap ((starIso T hv i).inv ≫ c.map) :=
    EtaleChart.coordIdeal_eq (starChart T hv i c) S
  have h2 : (c.coordIdeal S).comap (starIso T hv i).inv
      = ((coordSubspaceIdeal T.base n S).comap c.map).comap (starIso T hv i).inv :=
    congrArg (fun J => J.comap (starIso T hv i).inv) (EtaleChart.coordIdeal_eq c S)
  exact h1.trans (key.trans h2.symm)

private theorem compactSpace_of_quasiCompact {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem exists_goodCoverPiece (T : MarkedTriple.{u}) (hv : T.Valid)
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (h : ∀ x : ↥T.scheme,
      orderAt (MaxContactStep.tunedIdeal T hv) x ≤ ((MaxContactStep.tuneMult T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (coSupport (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : EtaleChart T.structMap V n) (j : Fin n),
            J = c.coordIdeal {j} ∧
              MaxContactBody.IsMaxContactCoord T.base T.structMap
                (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T) c j) := by
  classical
  have := hv.charZero
  have := hv.smooth
  have hm : 1 ≤ MaxContactStep.tuneMult T := one_le_tuneExp T.mult
  by_cases hx : x ∈ coSupport (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T)
  · have hord : orderAt (MaxContactStep.tunedIdeal T hv) x
        = ((MaxContactStep.tuneMult T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((mem_coSupport_iff _ _ _).1 hx)
    obtain ⟨V, hVaff, hxV, n, c, j, hmc, -⟩ :=
      exists_isMaxContactCoord T.base T.structMap (MaxContactStep.tunedIdeal T hv) hm x hord
    exact ⟨V, c.coordIdeal {j}, hxV, hVaff, Or.inr ⟨n, c, j, rfl, hmc⟩⟩
  · have hcl : IsClosed
        (coSupport (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T)) :=
      isClosed_coSupport T.base T.structMap _ _
    obtain ⟨V, n, hxV, hVW, hVaff, -⟩ :=
      exists_etaleChart_subset T.structMap x
        ⟨(coSupport (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))ᶜ,
          hcl.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, hVaff, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem exists_isGoodCover (T : MarkedTriple.{u}) (hv : T.Valid)
    (h : ∀ x : ↥T.scheme,
      orderAt (MaxContactStep.tunedIdeal T hv) x ≤ ((MaxContactStep.tuneMult T : ℕ) : ℕ∞)) :
    ∃ D : MaxContactBody.CoverData T,
      MaxContactBody.IsGoodCover T D hv.locallyOfFiniteType (MaxContactStep.tunedIdeal T hv)
        (MaxContactStep.tuneMult T) := by
  classical
  have := hv.locallyOfFiniteType
  have : CompactSpace ↥T.scheme := compactSpace_of_quasiCompact T.structMap hv.quasiCompact
  choose V J hxV hVaff hdich using exists_goodCoverPiece T hv h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            finiteIdx := inferInstance,
            opens := fun i => V i.1,
            localIdeal := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => hVaff i.1
  · exact fun i => hdich i.1

def tunedTriple (T : MarkedTriple.{u}) (hv : T.Valid) : MarkedTriple.{u} where
  base := T.base
  scheme := T.scheme
  structMap := T.structMap
  ideal := MaxContactStep.tunedIdeal T hv
  mult := MaxContactStep.tuneMult T
  boundary := T.boundary

@[simp] theorem tunedTriple_base (T : MarkedTriple.{u}) (hv : T.Valid) :
    (tunedTriple T hv).base = T.base := rfl

@[simp] theorem tunedTriple_scheme (T : MarkedTriple.{u}) (hv : T.Valid) :
    (tunedTriple T hv).scheme = T.scheme := rfl

@[simp] theorem tunedTriple_structMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    (tunedTriple T hv).structMap = T.structMap := rfl

@[simp] theorem tunedTriple_ideal (T : MarkedTriple.{u}) (hv : T.Valid) :
    (tunedTriple T hv).ideal = MaxContactStep.tunedIdeal T hv := rfl

@[simp] theorem tunedTriple_mult (T : MarkedTriple.{u}) (hv : T.Valid) :
    (tunedTriple T hv).mult = MaxContactStep.tuneMult T := rfl

@[simp] theorem tunedTriple_boundary (T : MarkedTriple.{u}) (hv : T.Valid) :
    (tunedTriple T hv).boundary = T.boundary := rfl

theorem valid_tunedTriple (T : MarkedTriple.{u}) (hv : T.Valid)
    (hnz : NonzeroOnComponents (MaxContactStep.tunedIdeal T hv)) :
    (tunedTriple T hv).Valid :=
  { charZero := hv.charZero
    locallyOfFiniteType := hv.locallyOfFiniteType
    nonzeroOnComponents := hnz
    one_le_mult := one_le_tuneExp T.mult
    quasiCompact := hv.quasiCompact
    smooth := hv.smooth
    snc := hv.snc }

theorem coverTriple_eq_pullbackAlong (T : MarkedTriple.{u}) (hv : T.Valid) :
    MaxContactStep.coverTriple T hv =
      (tunedTriple T hv).pullbackAlong (MaxContactStep.coverData T hv).total
        (MaxContactStep.coverMap T hv ≫ T.structMap) (MaxContactStep.coverMap T hv) :=
  rfl

theorem isAffine_coverTriple_scheme (T : MarkedTriple.{u}) (hv : T.Valid)
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T)) :
    AlgebraicGeometry.IsAffine (MaxContactStep.coverTriple T hv).scheme :=
  isAffine_opensCoprod T.scheme (MaxContactStep.coverData T hv).opens hgood.isAffine

theorem quasiCompact_coverMap_comp (T : MarkedTriple.{u}) (hv : T.Valid)
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T)) :
    AlgebraicGeometry.QuasiCompact (MaxContactStep.coverMap T hv ≫ T.structMap) := by
  have : AlgebraicGeometry.IsAffine ((MaxContactStep.coverData T hv).total) :=
    isAffine_coverTriple_scheme T hv hgood
  have : AlgebraicGeometry.IsAffine (MaxContactStep.coverTriple T hv).scheme :=
    isAffine_coverTriple_scheme T hv hgood
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U _hU _hUc
  by_cases hUe : U = ∅
  · subst hUe
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have hUu : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hUe
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst hUu
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem valid_coverTriple (ci : OrderRed.CorrectnessInputs.{u}) (T : MarkedTriple.{u})
    (hv : T.Valid)
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))
    (hnz : NonzeroOnComponents (MaxContactStep.tunedIdeal T hv)) :
    (MaxContactStep.coverTriple T hv).Valid := by
  have hsm : AlgebraicGeometry.Smooth (MaxContactStep.coverMap T hv) :=
    MaxContactStep.smooth_coverMap_of_valid T hv
  have hqc : AlgebraicGeometry.QuasiCompact (MaxContactStep.coverMap T hv ≫ T.structMap) :=
    quasiCompact_coverMap_comp T hv hgood
  have key :=
    @OrderRed.CorrectnessInputs.valid_pullbackAlong ci (tunedTriple T hv)
      (valid_tunedTriple T hv hnz) (MaxContactStep.coverData T hv).total
      (MaxContactStep.coverMap T hv ≫ T.structMap) (MaxContactStep.coverMap T hv) hsm hqc rfl
  exact key

private theorem isEmpty_irreducibleCloseds {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem topologicalKrullDim_le_of_isEmpty {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := isEmpty_irreducibleCloseds h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem topologicalKrullDim_ne_bot {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem topologicalKrullDim_le_of_isOpenImmersion {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem topologicalKrullDim_starOpen_le (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    topologicalKrullDim
        ↥(↑(starOpen T hv i) : Set ↥(MaxContactStep.coverTriple T hv).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((starOpen T hv i).ι ≫ MaxContactStep.coverMap T hv) := by
    rw [starOpen_ι_comp_coverMap T hv i]
    infer_instance
  exact topologicalKrullDim_le_of_isOpenImmersion
    ((starOpen T hv i).ι ≫ MaxContactStep.coverMap T hv) hψ

theorem coverTriple_dim_le (T : MarkedTriple.{u}) (hv : T.Valid) :
    schemeDim (MaxContactStep.coverTriple T hv).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := hv.topologicalKrullDim_lt_top
  by_cases hTe : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(MaxContactStep.coverTriple T hv).scheme :=
      ⟨fun x => hTe.elim ((MaxContactStep.coverMap T hv).base x)⟩
    exact schemeDim_le_schemeDim_of_topologicalKrullDim_le _ _
      (topologicalKrullDim_le_of_isEmpty hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp hTe
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := topologicalKrullDim_ne_bot y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have hmtop : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hmtop
    have hdeq : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine schemeDim_le_schemeDim_of_topologicalKrullDim_le _ _ ?_ hd
    rw [hdeq]
    refine topologicalKrullDim_le_of_isOpenCover
      (fun i : (MaxContactStep.coverData T hv).idx =>
        (↑(starOpen T hv i) : Set ↥(MaxContactStep.coverTriple T hv).scheme))
      (fun i => (starOpen T hv i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := exists_mem_starOpen T hv x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have exists_opens_agree_mem := topologicalKrullDim_starOpen_le T hv i
      rw [hdeq] at exists_opens_agree_mem
      exact exists_opens_agree_mem

end StarCover

end Hironaka

end
