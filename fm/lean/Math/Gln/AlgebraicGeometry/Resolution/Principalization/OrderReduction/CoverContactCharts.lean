import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Derivations.SmoothDerivBaseChange
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.ChartMapProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem comapEtale_comp_struct {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : EtaleChart q U n) :
    (morphismRestrict g U ≫ c.map) ≫ affineSpaceStruct k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.comp_struct, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem comapEtale_isEtale {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleChart q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.isEtale
  infer_instance

def EtaleChart.comapEtale {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleChart q U n) :
    EtaleChart (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  comp_struct := comapEtale_comp_struct g c
  isEtale := comapEtale_isEtale g c

@[simp] theorem EtaleChart.comapEtale_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleChart q U n) :
    (EtaleChart.comapEtale g c).map = morphismRestrict g U ≫ c.map := rfl

def pushIdeal {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem pushIdeal_eq_imageIdeal {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    pushIdeal f I = imageIdeal f I :=
  le_antisymm (sSup_le fun _ hJ => Scheme.IdealSheafData.le_map_iff_comap_le.mpr hJ)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem coverContact_eq_iInf (T : MarkedTriple.{u}) (hv : T.Valid) :
    MaxContactStep.coverContact T hv =
      ⨅ i : (MaxContactStep.coverData T hv).idx,
        pushIdeal (StarCover.starι T hv i) ((MaxContactStep.coverData T hv).localIdeal i) := by
  have h : ∀ i : (MaxContactStep.coverData T hv).idx,
      imageIdeal ((MaxContactStep.coverData T hv).ι i)
          ((MaxContactStep.coverData T hv).localIdeal i) =
        pushIdeal (StarCover.starι T hv i)
          ((MaxContactStep.coverData T hv).localIdeal i) :=
    fun _ => (pushIdeal_eq_imageIdeal _ _).symm
  show (MaxContactStep.coverData T hv).glueIdeal = _
  unfold MaxContactBody.CoverData.glueIdeal
  exact iInf_congr h

theorem coverContact_le_pushIdeal (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    MaxContactStep.coverContact T hv ≤
      pushIdeal (StarCover.starι T hv i) ((MaxContactStep.coverData T hv).localIdeal i) := by
  refine le_trans (le_of_eq (coverContact_eq_iInf T hv)) ?_
  exact iInf_le (fun j : (MaxContactStep.coverData T hv).idx =>
    pushIdeal (StarCover.starι T hv j) ((MaxContactStep.coverData T hv).localIdeal j)) i

theorem comap_coverContact_le (T : MarkedTriple.{u}) (hv : T.Valid)
    (i : (MaxContactStep.coverData T hv).idx) :
    (MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i) ≤
      (MaxContactStep.coverData T hv).localIdeal i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((coverContact_le_pushIdeal T hv i).trans_eq (pushIdeal_eq_imageIdeal _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem range_opens_ι_subset {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem comap_comap_of_comm {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem restrictIdeal_starOpen_coverContact (T : MarkedTriple.{u}) (hv : T.Valid)
    (hres : ∀ i : (MaxContactStep.coverData T hv).idx,
      (MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i) =
        (MaxContactStep.coverData T hv).localIdeal i)
    (i : (MaxContactStep.coverData T hv).idx) :
    @restrictIdeal (MaxContactStep.coverTriple T hv).scheme
        (MaxContactStep.coverContact T hv) (StarCover.starOpen T hv i) =
      ((MaxContactStep.coverData T hv).localIdeal i).comap (StarCover.starIso T hv i).inv :=
  (StarCover.restrictIdeal_starOpen T hv i (MaxContactStep.coverContact T hv)).trans
    (congrArg (fun J : (StarCover.coverPiece T hv i).IdealSheafData =>
      J.comap (StarCover.starIso T hv i).inv) (hres i))

theorem isAdmissibleHypersurface_coverContact (T : MarkedTriple.{u}) (hv : T.Valid)
    [AlgebraicGeometry.LocallyOfFiniteType (MaxContactStep.coverTriple T hv).structMap]
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))
    (hres : ∀ i : (MaxContactStep.coverData T hv).idx,
      (MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i) =
        (MaxContactStep.coverData T hv).localIdeal i) :
    IsAdmissibleHypersurface (MaxContactStep.coverTriple T hv).base
      (MaxContactStep.coverTriple T hv).structMap (MaxContactStep.coverTriple T hv).ideal
      (MaxContactStep.tuneMult T) (MaxContactStep.coverContact T hv) := by
  have := hv.charZero
  have := hv.smooth
  have := hv.locallyOfFiniteType
  have hftc : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.coverMap T hv ≫ T.structMap) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.coverTriple T hv).structMap)
  intro x
  obtain ⟨i, hxi⟩ := StarCover.exists_mem_starOpen T hv x
  have hAff0 : AlgebraicGeometry.IsAffine (StarCover.coverPiece T hv i) := hgood.isAffine i
  have hAffOpen : IsAffineOpen (StarCover.starOpen T hv i) :=
    isAffineOpen_opensRange (StarCover.starι T hv i)
  refine ⟨StarCover.starOpen T hv i, hAffOpen, hxi, ?_⟩
  have hcompι : StarCover.starι T hv i ≫ MaxContactStep.coverMap T hv =
      ((MaxContactStep.coverData T hv).opens i).ι :=
    sigmaι_opensCoprodDesc T.scheme (MaxContactStep.coverData T hv).opens i
  have hsub : ∀ y : ↥(MaxContactStep.coverTriple T hv).scheme,
      y ∈ (↑(StarCover.starOpen T hv i) :
        Set ↥(MaxContactStep.coverTriple T hv).scheme) →
      (MaxContactStep.coverMap T hv).base y ∈
        (↑((MaxContactStep.coverData T hv).opens i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (StarCover.starι T hv i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (MaxContactStep.coverMap T hv).base ((StarCover.starι T hv i).base z) =
        ((MaxContactStep.coverData T hv).opens i).ι.base z := by
      rw [← hcompι]
      rfl
    rw [hz]
    exact range_opens_ι_subset _ ⟨z, rfl⟩
  rcases hgood.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, hmc⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have hy3 : y ∈ coSupport
          ((MaxContactStep.tunedIdeal T hv).comap (MaxContactStep.coverMap T hv))
          (MaxContactStep.tuneMult T) := hy
      rw [coSupport_comap T.base T.structMap (MaxContactStep.coverMap T hv)
        (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T)] at hy3
      have hy4 : (MaxContactStep.coverMap T hv).base y ∈
          coSupport (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T) := hy3
      exact (Set.disjoint_left.mp hdisj) hy4 (hsub y hy2)
    · rw [restrictIdeal_starOpen_coverContact T hv hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, StarCover.starChart T hv i c, j, ?_, ?_⟩
    · rw [restrictIdeal_starOpen_coverContact T hv hres i, hloc]
      exact (StarCover.starChart_coordIdeal T hv i c {j}).symm
    · have hmc' : c.coordIdeal {j} ≤
          (maxContactIdeal T.base T.structMap (MaxContactStep.tunedIdeal T hv)
            (MaxContactStep.tuneMult T)).comap
            ((MaxContactStep.coverData T hv).opens i).ι := hmc
      have hmax : maxContactIdeal (MaxContactStep.coverTriple T hv).base
            (MaxContactStep.coverTriple T hv).structMap
            (MaxContactStep.coverTriple T hv).ideal (MaxContactStep.tuneMult T) =
          (maxContactIdeal T.base T.structMap (MaxContactStep.tunedIdeal T hv)
            (MaxContactStep.tuneMult T)).comap (MaxContactStep.coverMap T hv) :=
        derivIdealSheafIter_comap T.base T.structMap (MaxContactStep.coverMap T hv)
          (MaxContactStep.tuneMult T - 1) (MaxContactStep.tunedIdeal T hv)
      have h1 : (StarCover.starChart T hv i c).coordIdeal {j}
          = (c.coordIdeal {j}).comap (StarCover.starIso T hv i).inv :=
        StarCover.starChart_coordIdeal T hv i c {j}
      have h2 := comap_comap_of_comm (StarCover.starOpen T hv i).ι
        (MaxContactStep.coverMap T hv)
        (StarCover.starIso T hv i).inv ((MaxContactStep.coverData T hv).opens i).ι
        (StarCover.starOpen_ι_comp_coverMap T hv i)
        (maxContactIdeal T.base T.structMap (MaxContactStep.tunedIdeal T hv)
          (MaxContactStep.tuneMult T))
      have h3 : (c.coordIdeal {j}).comap (StarCover.starIso T hv i).inv ≤
          ((maxContactIdeal T.base T.structMap (MaxContactStep.tunedIdeal T hv)
            (MaxContactStep.tuneMult T)).comap
              ((MaxContactStep.coverData T hv).opens i).ι).comap
            (StarCover.starIso T hv i).inv :=
        Scheme.IdealSheafData.comap_mono _ hmc'
      show (StarCover.starChart T hv i c).coordIdeal {j} ≤
        restrictIdeal (maxContactIdeal (MaxContactStep.coverTriple T hv).base
          (MaxContactStep.coverTriple T hv).structMap
          (MaxContactStep.coverTriple T hv).ideal (MaxContactStep.tuneMult T))
          (StarCover.starOpen T hv i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem orderReduction_lemma7 (T : MarkedTriple.{u}) (hv : T.Valid)
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))
    (hres : ∀ i : (MaxContactStep.coverData T hv).idx,
      (MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i) =
        (MaxContactStep.coverData T hv).localIdeal i)
    (x : ↥(MaxContactStep.coverTriple T hv).scheme) :
    CoordinatesDef3 (MaxContactStep.coverTriple T hv).structMap
      [MaxContactStep.coverContact T hv] x := by
  obtain ⟨i, hxi⟩ := StarCover.exists_mem_starOpen T hv x
  have h1 := StarCover.restrictIdeal_starOpen T hv i (MaxContactStep.coverContact T hv)
  rcases hgood.dichotomy i with ⟨_hdisj, htop⟩ | ⟨n, c, j, hlocal, _hmc⟩
  · have h2 : ((MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i)).comap
        (StarCover.starIso T hv i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have hsm : AlgebraicGeometry.Smooth (MaxContactStep.coverTriple T hv).structMap := by
      have := MaxContactStep.smooth_coverMap_of_valid T hv
      have := hv.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (MaxContactStep.coverMap T hv ≫ T.structMap))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      exists_etaleChart_subset (MaxContactStep.coverTriple T hv).structMap x
        (StarCover.starOpen T hv i) hxi
    have keyU : restrictIdeal (MaxContactStep.coverContact T hv) U = ⊤ := by
      apply restrictIdeal_eq_top_of_le <;> assumption
    refine coordinates_lemma21 ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t hrt _hst
      simp at hrt
    · intro r hr _hnone
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact keyU
    · intro r _hr t hrt
      simp at hrt
  · have h2 : ((MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i)).comap
        (StarCover.starIso T hv i).inv = (StarCover.starChart T hv i c).coordIdeal {j} := by
      rw [hres i, hlocal, StarCover.starChart_coordIdeal]
    have key := h1.trans h2
    refine coordinates_lemma21
      ⟨StarCover.starOpen T hv i, hxi, n, StarCover.starChart T hv i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t _hrt _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t hrt
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj hrt
      exact key

theorem orderReduction_lemma11 (T : MarkedTriple.{u}) (hv : T.Valid)
    (hgood : MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
      (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T))
    (hres : ∀ i : (MaxContactStep.coverData T hv).idx,
      (MaxContactStep.coverContact T hv).comap (StarCover.starι T hv i) =
        (MaxContactStep.coverData T hv).localIdeal i)
    (hsm : IsSmoothDivisor (MaxContactStep.coverTriple T hv).structMap
      (MaxContactStep.coverContact T hv)) :
    CoordinatesDef2 (MaxContactStep.coverTriple T hv).structMap
      [MaxContactStep.coverContact T hv] := by
  refine (coordinates_lemma28 _ _).mpr
    ⟨?_, fun x => orderReduction_lemma7 T hv hgood hres x⟩
  intro D hD
  have hD' : D = MaxContactStep.coverContact T hv := List.mem_singleton.mp hD
  subst hD'
  exact hsm

end Hironaka

end
