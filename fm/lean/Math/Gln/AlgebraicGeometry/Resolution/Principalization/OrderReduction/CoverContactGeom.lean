import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Coproduct
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoverContactCharts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka.CoverContactGeom

private theorem map_iInf_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem bijective_appLE_image {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem ideal_iInf_apply {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem comap_iInf {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    bijective_appLE_image f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    ideal_iInf_apply J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    ideal_iInf_apply (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, map_iInf_of_bijective _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem ker_comp_comap_self {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact Hironaka.comap_ker_subschemeι_comp I f

theorem ker_comp_comap_eq_top {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine Hironaka.comap_eq_top_of_notMem_support f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : MarkedTriple.{u}) (hv : T.Valid)

instance instIsClosedImmersionStarι (i : (MaxContactStep.coverData T hv).idx) :
    IsClosedImmersion (StarCover.starι T hv i) :=
  Hironaka.isClosedImmersion_sigmaι
    (fun j : (MaxContactStep.coverData T hv).idx => StarCover.coverPiece T hv j) i

theorem isClosedImmersion_starι (i : (MaxContactStep.coverData T hv).idx) :
    IsClosedImmersion (StarCover.starι T hv i) :=
  instIsClosedImmersionStarι T hv i

theorem quasiCompact_starι (i : (MaxContactStep.coverData T hv).idx) :
    QuasiCompact (StarCover.starι T hv i) :=
  Hironaka.quasiCompact_sigmaι
    (fun j : (MaxContactStep.coverData T hv).idx => StarCover.coverPiece T hv j) i

instance instQuasiCompactStarι (i : (MaxContactStep.coverData T hv).idx) :
    QuasiCompact (StarCover.starι T hv i) :=
  quasiCompact_starι T hv i

theorem starι_base_ne {i j : (MaxContactStep.coverData T hv).idx} (hij : i ≠ j)
    (x : ↥(StarCover.coverPiece T hv i)) (y : ↥(StarCover.coverPiece T hv j)) :
    (StarCover.starι T hv i).base x ≠ (StarCover.starι T hv j).base y := by
  exact Hironaka.sigmaι_base_ne
    (fun k : (MaxContactStep.coverData T hv).idx => StarCover.coverPiece T hv k) hij x y

theorem ker_starι_comap_self (i : (MaxContactStep.coverData T hv).idx) :
    ((((MaxContactStep.coverData T hv).localIdeal i).subschemeι ≫
        StarCover.starι T hv i).ker).comap (StarCover.starι T hv i) =
      (MaxContactStep.coverData T hv).localIdeal i := by
  exact ker_comp_comap_self (StarCover.starι T hv i) _

theorem ker_starι_comap_other {i j : (MaxContactStep.coverData T hv).idx} (hij : i ≠ j) :
    ((((MaxContactStep.coverData T hv).localIdeal j).subschemeι ≫
        StarCover.starι T hv j).ker).comap (StarCover.starι T hv i) = ⊤ := by
  exact ker_comp_comap_eq_top (StarCover.starι T hv i) (StarCover.starι T hv j)
    (starι_base_ne T hv hij) _

theorem comap_coverContact_starι (i : (MaxContactStep.coverData T hv).idx) :
    (MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i) =
      (MaxContactStep.coverData T hv).localIdeal i := by
  have key : (⨅ j : (MaxContactStep.coverData T hv).idx,
      (((MaxContactStep.coverData T hv).localIdeal j).subschemeι ≫
        StarCover.starι T hv j).ker).comap (StarCover.starι T hv i) =
      (MaxContactStep.coverData T hv).localIdeal i := by
    rw [comap_iInf]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (ker_starι_comap_self T hv i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (ker_starι_comap_self T hv _).symm
    · rw [ker_starι_comap_other T hv h.symm]
      exact le_top
  exact key

theorem restrictIdeal_coverContact_starOpen (i : (MaxContactStep.coverData T hv).idx) :
    restrictIdeal (X := (MaxContactStep.coverTriple T hv).scheme)
        (MaxContactStep.coverContact T hv) (StarCover.starOpen T hv i) =
      ((MaxContactStep.coverData T hv).localIdeal i).comap (StarCover.starIso T hv i).inv := by
  rw [StarCover.restrictIdeal_starOpen T hv i (MaxContactStep.coverContact T hv)]
  exact congrArg
    (fun J : (StarCover.coverPiece T hv i).IdealSheafData =>
      J.comap (StarCover.starIso T hv i).inv)
    (comap_coverContact_starι T hv i)

theorem coverContact_isAdmissible
    [AlgebraicGeometry.LocallyOfFiniteType (MaxContactStep.coverTriple T hv).structMap]
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T)) :
    IsAdmissibleHypersurface (MaxContactStep.coverTriple T hv).base
      (MaxContactStep.coverTriple T hv).structMap (MaxContactStep.coverTriple T hv).ideal
      (MaxContactStep.tuneMult T) (MaxContactStep.coverContact T hv) :=
  Hironaka.isAdmissibleHypersurface_coverContact T hv hgood (comap_coverContact_starι T hv)

theorem orderReduction_lemma8
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))
    (x : ↥(MaxContactStep.coverTriple T hv).scheme) :
    CoordinatesDef3 (MaxContactStep.coverTriple T hv).structMap
      [MaxContactStep.coverContact T hv] x :=
  Hironaka.orderReduction_lemma7 T hv hgood (comap_coverContact_starι T hv) x

theorem orderReduction_lemma12
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))
    (hsm : IsSmoothDivisor (MaxContactStep.coverTriple T hv).structMap
      (MaxContactStep.coverContact T hv)) :
    CoordinatesDef2 (MaxContactStep.coverTriple T hv).structMap
      [MaxContactStep.coverContact T hv] :=
  Hironaka.orderReduction_lemma11 T hv hgood (comap_coverContact_starι T hv) hsm

end Hironaka.CoverContactGeom

end
