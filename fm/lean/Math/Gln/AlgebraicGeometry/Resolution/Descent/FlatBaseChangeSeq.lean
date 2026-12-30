import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupFlat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace Hironaka

namespace BlowupSeq

variable {X : Scheme.{u}}

@[simp]
theorem down_refl_eq_id (s : BlowupSeq X) {i : ℕ} (h : i ≤ i) :
    s.down h = 𝟙 (s.obj i) := by
  rw [s.down_def, show ((homOfLE h).op : op i ⟶ op i) = 𝟙 (op i) from rfl, s.tower.map_id]

theorem isoZero_inv_comp_structMap_zero (s : BlowupSeq X) :
    s.isoZero.inv ≫ s.structMap 0 = 𝟙 X := by
  rw [s.structMap_zero, s.isoZero.inv_hom_id]

theorem structMap_zero_comp_isoZero_inv (s : BlowupSeq X) :
    s.structMap 0 ≫ s.isoZero.inv = 𝟙 (s.obj 0) := by
  rw [s.structMap_zero, s.isoZero.hom_inv_id]

instance instIsIsoStructMapZero (s : BlowupSeq X) : IsIso (s.structMap 0) := by
  rw [s.structMap_zero]
  infer_instance

@[reassoc, simp]
theorem pullbackMap_comp_fst (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackMap φ h ≫ pullback.fst φ (s.structMap i) = pullback.fst φ (s.structMap i') :=
  s.pullbackMap_fst φ h

@[reassoc, simp]
theorem pullbackMap_comp_snd (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackMap φ h ≫ pullback.snd φ (s.structMap i) =
      pullback.snd φ (s.structMap i') ≫ s.down h :=
  s.pullbackMap_snd φ h

private theorem baseChangeTower_map_id_aux (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a : ℕ} (h : a ≤ a) :
    s.pullbackMap φ h = 𝟙 (pullback φ (s.structMap a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullbackMap_fst, Category.id_comp]
  · rw [s.pullbackMap_snd, s.down_refl_eq_id, Category.comp_id, Category.id_comp]

private theorem baseChangeTower_map_comp_aux (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hca : c ≤ a) :
    s.pullbackMap φ hca = s.pullbackMap φ hba ≫ s.pullbackMap φ hcb := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullbackMap_fst, Category.assoc, s.pullbackMap_fst, s.pullbackMap_fst]
  · rw [s.pullbackMap_snd, Category.assoc, s.pullbackMap_snd, ← Category.assoc,
      s.pullbackMap_snd, Category.assoc, s.down_trans]

def baseChangeTower (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback φ (s.structMap i.unop)
  map {_ _} f := s.pullbackMap φ (leOfHom f.unop)
  map_id i := baseChangeTower_map_id_aux s φ (leOfHom (𝟙 i).unop)
  map_comp {_ _ _} f g :=
    baseChangeTower_map_comp_aux s φ (leOfHom f.unop) (leOfHom g.unop) (leOfHom (f ≫ g).unop)

@[simp]
theorem baseChangeTower_obj (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    (s.baseChangeTower φ).obj (op i) = pullback φ (s.structMap i) := rfl

@[simp]
theorem baseChangeTower_map (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    (s.baseChangeTower φ).map (homOfLE h).op = s.pullbackMap φ h := rfl

theorem isIso_pullback_fst_zero (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.structMap 0)) := by
  have hcomm : (𝟙 X') ≫ φ = (φ ≫ inv (s.structMap 0)) ≫ s.structMap 0 := by
    simp
  refine ⟨pullback.lift (𝟙 X') (φ ≫ inv (s.structMap 0)) hcomm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [pullback.lift_fst]

instance instIsIsoPullbackFstStructMapZero (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.structMap 0)) :=
  s.isIso_pullback_fst_zero φ

def baseChangeIsoZero (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.baseChangeTower φ).obj (op 0) ≅ X' :=
  @asIso Scheme.{u} _ _ _ (pullback.fst φ (s.structMap 0)) (s.isIso_pullback_fst_zero φ)

@[simp]
theorem baseChangeIsoZero_hom (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.baseChangeIsoZero φ).hom = pullback.fst φ (s.structMap 0) := rfl

theorem isPullback_pullbackMap (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    IsPullback (pullback.snd φ (s.structMap (i + 1))) (s.pullbackMap φ (Nat.le_succ i))
      (s.blowupMap i) (pullback.snd φ (s.structMap i)) := by
  have t : IsPullback (pullback.snd φ (s.structMap i)) (pullback.fst φ (s.structMap i))
      (s.structMap i) φ := (IsPullback.of_hasPullback φ (s.structMap i)).flip
  have hfst : s.pullbackMap φ (Nat.le_succ i) ≫ pullback.fst φ (s.structMap i)
      = pullback.fst φ (s.structMap (i + 1)) := s.pullbackMap_fst φ (Nat.le_succ i)
  have hstruct : s.blowupMap i ≫ s.structMap i = s.structMap (i + 1) := by
    rw [s.blowupMap_eq_down, s.structMap_down]
  have hsnd : pullback.snd φ (s.structMap (i + 1)) ≫ s.blowupMap i
      = s.pullbackMap φ (Nat.le_succ i) ≫ pullback.snd φ (s.structMap i) := by
    rw [s.pullbackMap_snd, s.blowupMap_eq_down]
  have sq : IsPullback (pullback.snd φ (s.structMap (i + 1)))
      (s.pullbackMap φ (Nat.le_succ i) ≫ pullback.fst φ (s.structMap i))
      (s.blowupMap i ≫ s.structMap i) φ := by
    rw [hfst, hstruct]
    exact (IsPullback.of_hasPullback φ (s.structMap (i + 1))).flip
  exact sq.of_bot hsnd t

private theorem baseChangeSeq_isBlowup_aux (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) (hi : i < s.length) :
    IsBlowup ((s.baseChangeTower φ).map (homOfLE (Nat.le_succ i)).op)
      ((s.center i).comap (pullback.snd φ (s.structMap i))) :=
  (s.isBlowup_blowupMap i hi).of_isPullback_of_flat (pullback.snd φ (s.structMap i))
    (s.isPullback_pullbackMap φ i)

def baseChangeSeq (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] :
    BlowupSeq X' where
  length := s.length
  tower := s.baseChangeTower φ
  isoZero := s.baseChangeIsoZero φ
  center i := (s.center i).comap (pullback.snd φ (s.structMap i))
  isBlowup i hi := baseChangeSeq_isBlowup_aux s φ i hi

@[simp]
theorem baseChangeSeq_length (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : (s.baseChangeSeq φ).length = s.length := rfl

@[simp]
theorem baseChangeSeq_obj (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.baseChangeSeq φ).obj i = pullback φ (s.structMap i) := rfl

@[simp]
theorem baseChangeSeq_blowupMap (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.baseChangeSeq φ).blowupMap i = s.pullbackMap φ (Nat.le_succ i) := rfl

@[simp]
theorem baseChangeSeq_isoZero_hom (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] :
    (s.baseChangeSeq φ).isoZero.hom = pullback.fst φ (s.structMap 0) := rfl

@[simp]
theorem baseChangeSeq_center (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.baseChangeSeq φ).center i = (s.center i).comap (pullback.snd φ (s.structMap i)) := rfl

end BlowupSeq

theorem isStrictPullbackSeq_baseChangeSeq {X X' : Scheme.{u}} (s : BlowupSeq X) (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : IsStrictPullbackSeq φ (s.baseChangeSeq φ) s := by
  refine ⟨rfl, fun i _ => pullback.snd φ (s.structMap i), ?_, ?_, ?_⟩
  · show pullback.snd φ (s.structMap 0) ≫ s.isoZero.hom
      = pullback.fst φ (s.structMap 0) ≫ φ
    rw [← s.structMap_zero, pullback.condition]
  · intro i _
    exact s.isPullback_pullbackMap φ i
  · intro i _
    rfl

end Hironaka
