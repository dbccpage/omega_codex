import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MarkedBlowupSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem structMap_zero (s : MarkedBlowupSeq p I m E) :
    s.toBlowupSeq.structMap 0 = s.toBlowupSeq.isoZero.hom := by
  have h0 : s.toBlowupSeq.down (le_refl 0) = 𝟙 (s.toBlowupSeq.obj 0) := by
    rw [BlowupSeq.down_def]
    have hid : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [hid, CategoryTheory.Functor.map_id]
  rw [BlowupSeq.structMap_def, h0, Category.id_comp]

theorem structMap_succ_apply (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (x : ↥(s.toBlowupSeq.obj (i + 1))) :
    (s.toBlowupSeq.structMap (i + 1)).base x =
      (s.toBlowupSeq.structMap i).base ((s.toBlowupSeq.blowupMap i).base x) := by
  have h : s.toBlowupSeq.blowupMap i ≫ s.toBlowupSeq.structMap i =
      s.toBlowupSeq.structMap (i + 1) := by
    rw [s.toBlowupSeq.blowupMap_eq_down i]
    exact s.toBlowupSeq.structMap_down (Nat.le_succ i)
  rw [← h]
  rfl

theorem down_succ_apply (s : MarkedBlowupSeq p I m E) {j i : ℕ} (hj : j ≤ i)
    (x : ↥(s.toBlowupSeq.obj (i + 1))) :
    (s.toBlowupSeq.down (hj.trans (Nat.le_succ i))).base x =
      (s.toBlowupSeq.down hj).base ((s.toBlowupSeq.blowupMap i).base x) := by
  have h : s.toBlowupSeq.blowupMap i ≫ s.toBlowupSeq.down hj =
      s.toBlowupSeq.down (hj.trans (Nat.le_succ i)) := by
    rw [s.toBlowupSeq.blowupMap_eq_down i]
    exact s.toBlowupSeq.down_trans hj (Nat.le_succ i)
  rw [← h]
  rfl

theorem boundary_length (s : MarkedBlowupSeq p I m E) (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    (s.boundary i).length = E.length + i := by
  revert hi
  induction i with
  | zero =>
    intro _
    simp [s.boundary_zero]
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSeq.length := Nat.lt_of_succ_le hi
    have h1 : (s.boundary (n + 1)).length = (s.boundary n).length + 1 := by
      rw [s.boundary_succ n hn]
      simp
    have h2 : (s.boundary n).length = E.length + n := ih (le_of_lt hn)
    omega

theorem comap_ideal_le_ideal_succ (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (hi : i < s.toBlowupSeq.length) :
    (s.ideal i).comap (s.toBlowupSeq.blowupMap i) ≤ s.ideal (i + 1) := by
  rw [← s.ideal_succ i hi]
  exact fun U => Ideal.mul_le_right

theorem support_ideal_succ_subset (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (hi : i < s.toBlowupSeq.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.toBlowupSeq.obj (i + 1)))) ⊆
      ⇑(s.toBlowupSeq.blowupMap i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.toBlowupSeq.obj i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.comap_ideal_le_ideal_succ i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

theorem support_ideal_subset (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (hi : i ≤ s.toBlowupSeq.length) :
    (((s.ideal i).support : Set ↥(s.toBlowupSeq.obj i))) ⊆
      ⇑(s.toBlowupSeq.structMap i).base ⁻¹' ((I.support : Set ↥X)) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [s.ideal_zero, s.structMap_zero]
    exact (Scheme.IdealSheafData.support_comap _ _).le
  | succ n ih =>
    intro hi x hx
    have hn : n < s.toBlowupSeq.length := Nat.lt_of_succ_le hi
    have h1 : (s.toBlowupSeq.blowupMap n).base x ∈
        ((s.ideal n).support : Set ↥(s.toBlowupSeq.obj n)) :=
      s.support_ideal_succ_subset n hn hx
    have h2 : (s.toBlowupSeq.structMap n).base ((s.toBlowupSeq.blowupMap n).base x) ∈
        (I.support : Set ↥X) := ih (le_of_lt hn) h1
    show (s.toBlowupSeq.structMap (n + 1)).base x ∈ (I.support : Set ↥X)
    rw [s.structMap_succ_apply n x]
    exact h2

theorem support_center_subset (s : MarkedBlowupSeq p I m E) (hm : 1 ≤ m) (i : ℕ)
    (hi : i < s.toBlowupSeq.length) :
    (((s.toBlowupSeq.center i).support : Set ↥(s.toBlowupSeq.obj i))) ⊆
      ⇑(s.toBlowupSeq.structMap i).base ⁻¹' ((I.support : Set ↥X)) := by
  intro x hx
  have h1 : x ∈ coSupport (s.ideal i) m := s.center_order i hi hx
  have h2 : x ∈ coSupport (s.ideal i) 1 :=
    coSupport_subset_coSupport_of_le (s.ideal i) hm h1
  have h3 : x ∈ ((s.ideal i).support : Set ↥(s.toBlowupSeq.obj i)) :=
    (mem_coSupport_one_iff (s.ideal i) x).mp h2
  exact s.support_ideal_subset i (le_of_lt hi) h3

theorem centersOver_support (s : MarkedBlowupSeq p I m E) (hm : 1 ≤ m) :
    s.toBlowupSeq.CentersOver ((I.support : Set ↥X)) := by
  intro i hi
  exact s.support_center_subset hm i hi

end MarkedBlowupSeq

theorem MarkedTriple.Valid.isNoetherian {T : MarkedTriple.{u}} (hV : T.Valid) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.structMap := hV.quasiCompact
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact isNoetherian_of_locallyOfFiniteType T.structMap

end Hironaka
