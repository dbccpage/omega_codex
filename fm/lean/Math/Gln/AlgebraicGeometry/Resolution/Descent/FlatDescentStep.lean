import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupFlat
import Gln.AlgebraicGeometry.Resolution.Descent.IdealSheafFlatDescent
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace Hironaka

abbrev pullbackFstStage {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.structMap i)

abbrev pullbackSndStage {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.structMap i)

private theorem flat_of_isPullback_fst {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem isPullback_of_iso_apex {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {ps : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf ps f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ ps) f g := by
  have E : IsPullback e.hom (e.hom ≫ ps) ps (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem comap_map_center_of_descent {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.obj n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.structMap n) π g)
    (e : pullbackFstStage g t n ≅ pullbackSndStage g t n)
    (hcenter : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.structMap n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.structMap n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.structMap n)
      = pullback.fst (pullback.fst g g) (t.structMap n))
    (hgamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.structMap n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structMap n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have S2top : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.structMap n))
      (pullback.fst (pullback.fst g g) (t.structMap n)) (t.structMap n) (pullback.snd g g) := by
    have h := isPullback_of_iso_apex
      (IsPullback.of_hasPullback (pullback.snd g g) (t.structMap n)).flip e
    rwa [hbase] at h
  have Big := S2top.paste_vert (IsPullback.of_hasPullback g g).flip
  have hcond : pullback.fst (pullback.fst g g) (t.structMap n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.structMap n) ≫ t.structMap n := pullback.condition
  rw [hcond, ← hsq.w] at Big
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.structMap n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structMap n) ≫ γ := by
    rw [Category.assoc]
    exact hgamma
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.structMap n))
      (pullback.snd (pullback.fst g g) (t.structMap n)) γ γ :=
    IsPullback.of_bot Big comm hsq
  refine comap_map_eq_of_isPullback γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact hcenter

theorem exists_descentComparison {W X : Scheme.{u}} {t : BlowupSeq W} {n : ℕ}
    (hn : n < t.length) {γ : t.obj n ⟶ X} (hflat : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.obj (n + 1) ⟶ blowup ((t.center n).map γ),
      q ≫ blowup.proj ((t.center n).map γ) = t.blowupMap n ≫ γ ∧
        IsPullback q (t.blowupMap n) (blowup.proj ((t.center n).map γ)) γ := by
  have := hflat
  have h' : IsBlowup (t.blowupMap n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.isBlowup_blowupMap n hn
  exact (blowup.isBlowup_proj ((t.center n).map γ)).exists_isPullback_of_flat γ h'

def descentComparison {W X : Scheme.{u}} {t : BlowupSeq W} {n : ℕ}
    (hn : n < t.length) {γ : t.obj n ⟶ X} (hflat : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.obj (n + 1) ⟶ blowup ((t.center n).map γ) :=
  (exists_descentComparison hn hflat hc).choose

theorem descentComparison_comp {W X : Scheme.{u}} {t : BlowupSeq W} {n : ℕ}
    (hn : n < t.length) {γ : t.obj n ⟶ X} (hflat : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    descentComparison hn hflat hc ≫ blowup.proj ((t.center n).map γ) = t.blowupMap n ≫ γ :=
  (exists_descentComparison hn hflat hc).choose_spec.1

theorem isPullback_descentComparison {W X : Scheme.{u}} {t : BlowupSeq W} {n : ℕ}
    (hn : n < t.length) {γ : t.obj n ⟶ X} (hflat : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (descentComparison hn hflat hc) (t.blowupMap n)
      (blowup.proj ((t.center n).map γ)) γ :=
  (exists_descentComparison hn hflat hc).choose_spec.2

theorem isPullback_descentComparison_base {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.obj n ⟶ X}
    (hflat : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.structMap n) π g) :
    IsPullback (descentComparison hn hflat hc) (t.structMap (n + 1))
      (blowup.proj ((t.center n).map γ) ≫ π) g := by
  have h := (isPullback_descentComparison hn hflat hc).paste_vert hsq
  rwa [← t.structMap_succ n] at h

theorem descentComparison_cocycle {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.obj n ⟶ X} (hflat : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (_hsq : IsPullback γ (t.structMap n) π g)
    (e : pullbackFstStage g t n ≅ pullbackSndStage g t n)
    (e' : pullbackFstStage g t (n + 1) ≅ pullbackSndStage g t (n + 1))
    (hee : e'.hom ≫ t.pullbackMap (pullback.snd g g) (Nat.le_succ n)
      = t.pullbackMap (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (hgamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.structMap n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structMap n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.structMap (n + 1)) ≫ descentComparison hn hflat hc
      = pullback.snd (pullback.fst g g) (t.structMap (n + 1)) ≫ descentComparison hn hflat hc := by
  have := hflat
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    flat_of_isPullback_fst (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (descentComparison hn hflat hc) :=
    flat_of_isPullback_fst (isPullback_descentComparison hn hflat hc)
  have hsnd1 : pullback.snd (pullback.fst g g) (t.structMap (n + 1)) ≫ t.blowupMap n
      = t.pullbackMap (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.structMap n) :=
    (t.pullbackMap_snd (pullback.fst g g) (Nat.le_succ n)).symm
  have hsnd2 : pullback.snd (pullback.snd g g) (t.structMap (n + 1)) ≫ t.blowupMap n
      = t.pullbackMap (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.structMap n) :=
    (t.pullbackMap_snd (pullback.snd g g) (Nat.le_succ n)).symm
  have hsnd1' : pullback.snd (pullback.fst g g) (t.structMap (n + 1)) ≫ t.blowupMap n ≫ γ
      = t.pullbackMap (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.structMap n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, hsnd1]
  have hsnd2' : pullback.snd (pullback.snd g g) (t.structMap (n + 1)) ≫ t.blowupMap n ≫ γ
      = t.pullbackMap (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.structMap n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, hsnd2]
  have hk : IsEffectiveCartier (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.structMap (n + 1)) ≫
        descentComparison hn hflat hc ≫ blowup.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact IsEffectiveCartier.comap_of_flat
      (IsEffectiveCartier.comap_of_flat (blowup.isBlowup_proj ((t.center n).map γ)).1
        (descentComparison hn hflat hc)) _
  refine IsBlowup.hom_ext (blowup.isBlowup_proj ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [descentComparison_comp hn hflat hc, hsnd2', hsnd1', ← Category.assoc, hee,
      Category.assoc, hgamma]
  · rw [Category.assoc]

structure DescentStepData {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.obj n ⟶ X)
    (e' : pullbackFstStage g t (n + 1) ≅ pullbackSndStage g t (n + 1)) where
  total : Scheme.{u}
  totalStruct : total ⟶ Y
  down : total ⟶ X
  totalCenter : X.IdealSheafData
  totalComparison : t.obj (n + 1) ⟶ total
  center_comap : totalCenter.comap γ = t.center n
  isBlowup_down : IsBlowup down totalCenter
  sq_comm : totalComparison ≫ down = t.blowupMap n ≫ γ
  isPullback_sq : IsPullback totalComparison (t.blowupMap n) down γ
  isPullback_base : IsPullback totalComparison (t.structMap (n + 1)) totalStruct g
  hom_comparison :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.structMap (n + 1)) ≫ totalComparison
      = pullback.snd (pullback.fst g g) (t.structMap (n + 1)) ≫ totalComparison
  structY_eq : totalStruct = down ≫ π

def descentStep {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.obj n ⟶ X)
    (hsq : IsPullback γ (t.structMap n) π g)
    (e : pullbackFstStage g t n ≅ pullbackSndStage g t n)
    (e' : pullbackFstStage g t (n + 1) ≅ pullbackSndStage g t (n + 1))
    (hee : e'.hom ≫ t.pullbackMap (pullback.snd g g) (Nat.le_succ n)
      = t.pullbackMap (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (hcenter : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.structMap n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.structMap n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.structMap n)
      = pullback.fst (pullback.fst g g) (t.structMap n))
    (hgamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.structMap n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structMap n) ≫ γ) :
    DescentStepData g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := flat_of_isPullback_fst hsq
  haveI _hqc : AlgebraicGeometry.QuasiCompact γ := quasiCompact_of_isPullback hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    comap_map_center_of_descent g t n π γ hsq e hcenter hbase hgamma
  { total := blowup ((t.center n).map γ)
    totalStruct := blowup.proj ((t.center n).map γ) ≫ π
    down := blowup.proj ((t.center n).map γ)
    totalCenter := (t.center n).map γ
    totalComparison := descentComparison hn hfl hc
    center_comap := hc
    isBlowup_down := blowup.isBlowup_proj ((t.center n).map γ)
    sq_comm := descentComparison_comp hn hfl hc
    isPullback_sq := isPullback_descentComparison hn hfl hc
    isPullback_base := isPullback_descentComparison_base g t hn π hfl hc hsq
    hom_comparison := descentComparison_cocycle g t hn π hfl hc hsq e e' hee hgamma
    structY_eq := rfl }

end Hironaka
