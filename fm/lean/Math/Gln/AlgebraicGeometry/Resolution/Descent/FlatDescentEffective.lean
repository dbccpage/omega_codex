import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentStep
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace Hironaka

private theorem baseChangeSeq_structMap_eq_fst_aux {X X' : Scheme.{u}} (s : BlowupSeq X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.baseChangeSeq φ).structMap i = pullback.fst φ (s.structMap i) := by
  induction i with
  | zero =>
    rw [BlowupSeq.structMap_zero, BlowupSeq.baseChangeSeq_isoZero_hom]
  | succ n ih =>
    have hb : (s.baseChangeSeq φ).blowupMap n ≫ (s.baseChangeSeq φ).structMap n
        = (s.baseChangeSeq φ).structMap (n + 1) := by
      rw [BlowupSeq.blowupMap_eq_down]
      exact BlowupSeq.structMap_down _ _
    rw [← hb, ih, BlowupSeq.baseChangeSeq_blowupMap]
    exact BlowupSeq.pullbackMap_comp_fst s φ _

theorem BlowupSeq.baseChangeSeq_structMap_eq_fst {X X' : Scheme.{u}} (s : BlowupSeq X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.baseChangeSeq φ).structMap i
      = eqToHom (s.baseChangeSeq_obj φ i) ≫ pullback.fst φ (s.structMap i) := by
  rw [baseChangeSeq_structMap_eq_fst_aux]
  exact (Category.id_comp _).symm

structure BlowupSeqDescentDatum {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W) where
  iso : ∀ i : ℕ, i ≤ t.length → (pullbackFstStage g t i ≅ pullbackSndStage g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.structMap i)
      = pullback.fst (pullback.fst g g) (t.structMap i)
  center_comap : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.structMap i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.structMap i))
  comp_step : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.pullbackMap (pullback.snd g g) (Nat.le_succ i)
      = t.pullbackMap (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom

private structure DescPack {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W)
    (D : BlowupSeqDescentDatum g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  gam : t.obj n ⟶ X
  hsq : n ≤ t.length → IsPullback gam (t.structMap n) str g
  descentField2 : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.structMap n) ≫ gam
      = pullback.snd (pullback.fst g g) (t.structMap n) ≫ gam

private structure DescStep {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W)
    (D : BlowupSeqDescentDatum g t) (n : ℕ) (P : DescPack g t D n) where
  next : DescPack g t D (n + 1)
  down : next.X ⟶ P.X
  cen : P.X.IdealSheafData
  hblow : n < t.length → IsBlowup down cen
  hpb : n < t.length → IsPullback next.gam (t.blowupMap n) down P.gam
  descentField1 : n < t.length → t.center n = cen.comap P.gam

private def descBase {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSeq W)
    (D : BlowupSeqDescentDatum g t) : DescPack g t D 0 where
  X := Y
  str := 𝟙 Y
  gam := t.structMap 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  descentField2 := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.structMap 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.structMap 0) ≫ t.structMap 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.structMap 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.structMap 0) ≫ t.structMap 0 := pullback.condition
    have c3 : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.structMap 0) ≫
          (t.structMap 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.structMap 0) ≫
            t.structMap 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.structMap 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.structMap 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, c3]
      _ = pullback.snd (pullback.fst g g) (t.structMap 0) ≫ (t.structMap 0 ≫ g) := by
          rw [c1, Category.assoc]

private def descStepOf {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) (D : BlowupSeqDescentDatum g t)
    (n : ℕ) (P : DescPack g t D n) : DescStep g t D n P :=
  if hn : n < t.length then
    let S := descentStep g t hn P.str P.gam (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.comp_step n hn) (D.center_comap n hn)
      (D.comp_fst n hn.le) (P.descentField2 hn.le)
    { next :=
        { X := S.total
          str := S.totalStruct
          gam := S.totalComparison
          hsq := fun _ => S.isPullback_base
          descentField2 := fun _ => S.hom_comparison }
      down := S.down
      cen := S.totalCenter
      hblow := fun _ => S.isBlowup_down
      hpb := fun _ => S.isPullback_sq
      descentField1 := fun _ => S.center_comap.symm }
  else
    { next :=
        { X := t.obj (n + 1)
          str := t.structMap (n + 1) ≫ g
          gam := 𝟙 (t.obj (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          descentField2 := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.blowupMap n ≫ P.gam
      cen := ⊤
      hblow := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      descentField1 := fun hlt => absurd hlt hn }

private def descPackSeq {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) (D : BlowupSeqDescentDatum g t)
    (n : ℕ) : DescPack g t D n :=
  Nat.rec (motive := fun m => DescPack g t D m) (descBase g t D)
    (fun m P => (descStepOf g t D m P).next) n

private def descObj {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) (D : BlowupSeqDescentDatum g t)
    (n : ℕ) : Scheme.{u} :=
  (descPackSeq g t D n).X

private def descDownMap {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) (D : BlowupSeqDescentDatum g t)
    (n : ℕ) : descObj g t D (n + 1) ⟶ descObj g t D n :=
  (descStepOf g t D n (descPackSeq g t D n)).down

private def descTower {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) (D : BlowupSeqDescentDatum g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (descDownMap g t D)

private def descResult {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W) (D : BlowupSeqDescentDatum g t) :
    BlowupSeq Y where
  length := t.length
  tower := descTower g t D
  isoZero := Iso.refl Y
  center := fun i => (descStepOf g t D i (descPackSeq g t D i)).cen
  isBlowup := fun i hi => by
    have hmap : (descTower g t D).map (homOfLE (Nat.le_succ i)).op = descDownMap g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (descDownMap g t D) i
    rw [hmap]
    exact (descStepOf g t D i (descPackSeq g t D i)).hblow hi

private theorem exists_isStrictPullbackSeq_of_descentDatum {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W)
    (D : BlowupSeqDescentDatum g t) : ∃ s : BlowupSeq Y, IsStrictPullbackSeq g t s := by
  refine ⟨descResult g t D, rfl, fun i _ => (descPackSeq g t D i).gam, ?_, ?_, ?_⟩
  · show (descPackSeq g t D 0).gam ≫ (descResult g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (descPackSeq g t D 0).gam = t.structMap 0 ≫ g := rfl
    rw [h0, BlowupSeq.structMap_zero]
    exact Category.comp_id _
  · intro i hi
    have hmap : (descResult g t D).blowupMap i = descDownMap g t D i := by
      rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.down_def]
      exact Functor.ofOpSequence_map_homOfLE_succ (descDownMap g t D) i
    rw [hmap]
    exact (descStepOf g t D i (descPackSeq g t D i)).hpb hi
  · intro i hi
    exact (descStepOf g t D i (descPackSeq g t D i)).descentField1 hi

theorem exists_blowupSeq_isStrictPullbackSeq_of_equiv_baseChangeSeq {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : BlowupSeq W)
    (h : (t.baseChangeSeq (pullback.fst g g)).Equiv (t.baseChangeSeq (pullback.snd g g))) :
    ∃ s : BlowupSeq Y, IsStrictPullbackSeq g t s := by
  obtain ⟨-, e, hzero, hstep, descentField1⟩ := h
  have hlp : (t.baseChangeSeq (pullback.fst g g)).length = t.length :=
    t.baseChangeSeq_length (pullback.fst g g)
  refine exists_isStrictPullbackSeq_of_descentDatum g t
    { iso := fun i hi => e i (by rw [hlp]; exact hi)
      comp_fst := ?_
      center_comap := ?_
      comp_step := ?_ }
  · intro i hi
    have key := BlowupSeq.iso_comp_structMap (t.baseChangeSeq (pullback.fst g g))
      (t.baseChangeSeq (pullback.snd g g)) _ e hstep hzero i (by rw [hlp]; exact hi)
    rw [baseChangeSeq_structMap_eq_fst_aux, baseChangeSeq_structMap_eq_fst_aux] at key
    exact key
  · intro i hi
    have key := descentField1 i (by rw [hlp]; exact hi)
    rw [BlowupSeq.baseChangeSeq_center, BlowupSeq.baseChangeSeq_center] at key
    exact key
  · intro i hi
    have key := hstep i (by rw [hlp]; exact hi)
    rw [BlowupSeq.baseChangeSeq_blowupMap, BlowupSeq.baseChangeSeq_blowupMap] at key
    exact key

end Hironaka
