import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpBasics
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem imageIdeal_eq_ker_subschemeι_comp {S X : Scheme.{u}} (f : S ⟶ X) (Z : S.IdealSheafData) :
    imageIdeal f Z = Scheme.Hom.ker (Z.subschemeι ≫ f) :=
  rfl

theorem support_imageIdeal_eq_image_support {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(imageIdeal ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) := by
  have hqc : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ ι) := inferInstance
  have hcl := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι
  have hrange : Set.range ⇑Z.subschemeι = (↑Z.support : Set ↥S) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι Z
  have hcomp : Set.range ⇑(Z.subschemeι ≫ ι) = ⇑ι '' (↑Z.support : Set ↥S) := by
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⇑Z.subschemeι y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hclosed : IsClosed (⇑ι '' (↑Z.support : Set ↥S)) :=
    hcl.isClosedMap _ Z.support.2
  have hsup : (↑(AlgebraicGeometry.Scheme.Hom.ker (Z.subschemeι ≫ ι)).support : Set ↥X)
      = closure (Set.range ⇑(Z.subschemeι ≫ ι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [imageIdeal_eq_ker_subschemeι_comp, hsup, hcomp, hclosed.closure_eq]

private theorem exists_iso_ker_subscheme {W X : Scheme.{u}} (g : W ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ e : W ≅ (Scheme.Hom.ker g).subscheme,
      e.hom ≫ (Scheme.Hom.ker g).subschemeι = g :=
  ⟨asIso (Scheme.Hom.toImage g), Scheme.Hom.toImage_imageι g⟩

private theorem smooth_of_smooth_iso_hom_comp {A A' B : Scheme.{u}} (e : A ≅ A') (p : A' ⟶ B)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ p)) : AlgebraicGeometry.Smooth p := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ p) := h
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ p) := inferInstance
  simpa using h2

theorem smooth_imageIdeal_subschemeι_comp {S X B : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) (f : X ⟶ B)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ ι ≫ f)) :
    AlgebraicGeometry.Smooth ((imageIdeal ι Z).subschemeι ≫ f) := by
  have : AlgebraicGeometry.IsClosedImmersion (Z.subschemeι ≫ ι) := inferInstance
  obtain ⟨e, he⟩ := exists_iso_ker_subscheme (Z.subschemeι ≫ ι)
  rw [imageIdeal_eq_ker_subschemeι_comp ι Z]
  refine smooth_of_smooth_iso_hom_comp e _ ?_
  rw [← Category.assoc, he, Category.assoc]
  exact h

namespace BlowupData

theorem proj_prepend_zero {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hZ : IsBlowup (CategoryStruct.id X) Z) (d : BlowupData X) :
    (BlowupData.prepend Z hZ d).proj 0 = CategoryStruct.id X := by
  rw [BlowupData.proj_zero, BlowupData.prepend_isoZero, CategoryTheory.Iso.refl_hom]

theorem proj_prepend_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hZ : IsBlowup (CategoryStruct.id X) Z) (d : BlowupData X) (t : ℕ) :
    (BlowupData.prepend Z hZ d).proj (t + 1) = d.proj t := by
  induction t with
  | zero =>
    have e1 : (BlowupData.prepend Z hZ d).proj (0 + 1)
        = (BlowupData.prepend Z hZ d).map 0 ≫ (BlowupData.prepend Z hZ d).proj 0 :=
      BlowupData.proj_succ (BlowupData.prepend Z hZ d) 0
    have e2 : (BlowupData.prepend Z hZ d).proj 0 = (BlowupData.prepend Z hZ d).isoZero.hom :=
      BlowupData.proj_zero (BlowupData.prepend Z hZ d)
    have e3 : (BlowupData.prepend Z hZ d).isoZero = Iso.refl X :=
      BlowupData.prepend_isoZero Z hZ d
    have e4 : (BlowupData.prepend Z hZ d).map 0 = d.isoZero.hom :=
      BlowupData.prepend_map_zero Z hZ d
    have e5 : d.proj 0 = d.isoZero.hom := BlowupData.proj_zero d
    rw [e1, e2, e3, e4, e5]
    exact Category.comp_id _
  | succ n ih =>
    have e1 : (BlowupData.prepend Z hZ d).proj (n + 1 + 1)
        = (BlowupData.prepend Z hZ d).map (n + 1) ≫ (BlowupData.prepend Z hZ d).proj (n + 1) :=
      BlowupData.proj_succ (BlowupData.prepend Z hZ d) (n + 1)
    have e2 : (BlowupData.prepend Z hZ d).map (n + 1) = d.map n :=
      BlowupData.prepend_map_succ Z hZ d n
    rw [e1, e2, ih]
    exact (BlowupData.proj_succ d n).symm

theorem ctrlIdeal_prepend_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hZ : IsBlowup (CategoryStruct.id X) Z) (d : BlowupData X)
    (I I₁ : X.IdealSheafData) (m : ℕ)
    (h1 : (BlowupData.prepend Z hZ d).ctrlIdeal I m 1 = I₁.comap d.isoZero.hom) (t : ℕ) :
    (BlowupData.prepend Z hZ d).ctrlIdeal I m (t + 1) = d.ctrlIdeal I₁ m t := by
  induction t with
  | zero => exact h1.trans (d.ctrlIdeal_zero I₁ m).symm
  | succ n ih =>
    rewrite [BlowupData.ctrlIdeal_succ (BlowupData.prepend Z hZ d) I m (n + 1),
      BlowupData.ctrlIdeal_succ d I₁ m n, ih,
      BlowupData.prepend_map_succ Z hZ d n, BlowupData.prepend_center_succ Z hZ d n]
    rfl

theorem bdry_prepend_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (hZ : IsBlowup (CategoryStruct.id X) Z) (d : BlowupData X)
    (E E₁ : List X.IdealSheafData)
    (h1 : (BlowupData.prepend Z hZ d).bdry E 1
      = List.map (fun D => D.comap d.isoZero.hom) E₁) (t : ℕ) :
    (BlowupData.prepend Z hZ d).bdry E (t + 1) = d.bdry E₁ t := by
  induction t with
  | zero =>
      rw [BlowupData.bdry_zero]
      exact h1
  | succ n ih =>
      rw [BlowupData.bdry_succ (BlowupData.prepend Z hZ d) E (n + 1),
        BlowupData.bdry_succ d E₁ n, ih, BlowupData.prepend_map_succ Z hZ d n,
        BlowupData.prepend_center_succ Z hZ d n]
      all_goals rfl

end BlowupData

namespace DivisorRedStep

theorem smooth_pushed_center_comp (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Smooth
      (((pushed hres hno T j hj I₀ E₀ s hpr).center t).subschemeι ≫
        ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap)) := by
  have hsm := s.center_smooth t ht
  have hemb := pushedEmb_comp_proj hres hno T j hj I₀ E₀ s hpr t
  have h2 : pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
        ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap)
      = s.structMap t ≫ (divEmb T j hj I₀ E₀ ≫ T.structMap) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
          (fun g : ((MarkedBlowupData.ofMarkedSeq s).obj t ⟶ T.scheme) => g ≫ T.structMap)
          hemb).trans (Category.assoc _ _ _))
  have key : AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫
      (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
        ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap))) :=
    Eq.mpr
      (congrArg
        (fun g : ((MarkedBlowupData.ofMarkedSeq s).obj t ⟶ Spec (CommRingCat.of T.base)) =>
          AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫ g)) h2)
      hsm
  exact Eq.mpr
    (congrArg
      (fun Z : ((pushed hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData =>
        AlgebraicGeometry.Smooth (Z.subschemeι ≫
          ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap)))
      (pushed_center_eq_imageIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t))
    (smooth_imageIdeal_subschemeι_comp (pushedEmb hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap) key)

theorem support_pushed_center_eq_image (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (t : ℕ) :
    (↑((pushed hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((pushed hres hno T j hj I₀ E₀ s hpr).obj t)) =
      ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr t) ''
        (↑((MarkedBlowupData.ofMarkedSeq s).center t).support :
          Set ↥((MarkedBlowupData.ofMarkedSeq s).obj t)) := by
  have h1 : (pushed hres hno T j hj I₀ E₀ s hpr).center t =
      imageIdeal (pushedEmb hres hno T j hj I₀ E₀ s hpr t) (s.center t) :=
    pushed_center_eq_imageIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t
  have h2 : (MarkedBlowupData.ofMarkedSeq s).center t = s.center t :=
    MarkedBlowupData.ofMarkedSeq_center s t
  rw [h1, h2]
  exact support_imageIdeal_eq_image_support
    (pushedEmb hres hno T j hj I₀ E₀ s hpr t) (s.center t)

end DivisorRedStep

end Hironaka
