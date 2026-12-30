import Mathlib
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Hironaka.BlowupSeq

variable {X : Scheme.{u}}

theorem down_def (s : BlowupSeq X) {i i' : ℕ} (h : i ≤ i') :
    s.down h = s.tower.map (homOfLE h).op := rfl

theorem down_trans (s : BlowupSeq X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    s.down hjl ≫ s.down hij = s.down (hij.trans hjl) :=
  (s.tower.map_comp (homOfLE hjl).op (homOfLE hij).op).symm

theorem down_self (s : BlowupSeq X) {i : ℕ} (h : i ≤ i) : s.down h = 𝟙 (s.obj i) := by
  rw [down_def, show (homOfLE h).op = 𝟙 (op i) from rfl, s.tower.map_id]

theorem blowupMap_eq_down (s : BlowupSeq X) (i : ℕ) :
    s.blowupMap i = s.down (Nat.le_succ i) := rfl

theorem isBlowup_blowupMap (s : BlowupSeq X) (i : ℕ) (h : i < s.length) :
    IsBlowup (s.blowupMap i) (s.center i) := s.isBlowup i h

theorem structMap_def (s : BlowupSeq X) (i : ℕ) :
    s.structMap i = s.down (Nat.zero_le i) ≫ s.isoZero.hom := rfl

theorem structMap_zero (s : BlowupSeq X) : s.structMap 0 = s.isoZero.hom := by
  rw [structMap_def, s.down_self, Category.id_comp]

theorem structMap_succ (s : BlowupSeq X) (i : ℕ) :
    s.structMap (i + 1) = s.blowupMap i ≫ s.structMap i := by
  rw [blowupMap_eq_down]
  exact (s.structMap_down (Nat.le_succ i)).symm

theorem topMap_eq_structMap (s : BlowupSeq X) : s.topMap = s.structMap s.length := rfl

theorem pullbackMap_fst (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackMap φ h ≫ pullback.fst φ (s.structMap i) = pullback.fst φ (s.structMap i') :=
  Eq.trans (pullback.lift_fst _ _ _) (Category.comp_id _)

theorem pullbackMap_snd (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackMap φ h ≫ pullback.snd φ (s.structMap i)
      = pullback.snd φ (s.structMap i') ≫ s.down h :=
  pullback.lift_snd _ _ _

end Hironaka.BlowupSeq
