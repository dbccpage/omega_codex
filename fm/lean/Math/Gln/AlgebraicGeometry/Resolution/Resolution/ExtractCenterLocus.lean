import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

namespace ExtractSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  (S : ExtractSetup k Y pY)

def ResolutionDef4 : Prop :=
  ∀ i, i < S.len → ∀ p : ↥(S.resolutionDef17 i),
    p ∈ (((S.resolutionDef9 i).support : TopologicalSpace.Closeds ↥(S.resolutionDef17 i)) :
        Set ↥(S.resolutionDef17 i)) →
      (S.resolutionDef10 i ≫ S.resolutionDef20).base p ∈
        ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def totalToBase (j : ℕ) : S.totalSpace j ⟶ Y :=
  Nat.rec (motive := fun j => S.totalSpace j ⟶ Y) S.totalIsoZero.hom
    (fun j ih => S.transition j ≫ ih) j

@[simp] theorem totalToBase_zero : S.totalToBase 0 = S.totalIsoZero.hom := rfl

@[simp] theorem totalToBase_succ (j : ℕ) :
    S.totalToBase (j + 1) = S.transition j ≫ S.totalToBase j := rfl

theorem totalToBase_eq_rawSeq_structMap (h : S.IsExtractionBlowup) (j : ℕ) :
    S.totalToBase j = (S.rawSeq h).structMap j := by
  induction j with
  | zero =>
      show S.totalIsoZero.hom = (S.rawSeq h).structMap 0
      rw [(S.rawSeq h).structMap_zero]
      rfl
  | succ j ih =>
      have hb : (S.rawSeq h).blowupMap j = S.transition j := S.totalTower_map_succ j
      rw [totalToBase_succ, ih, (S.rawSeq h).structMap_succ, hb]
      rfl

theorem inl_comp_totalToBase (j : ℕ) :
    (coprod.inl : S.resolutionDef17 j ⟶ S.totalSpace j) ≫ S.totalToBase j =
      S.resolutionDef10 j ≫ S.resolutionDef20 := by
  induction j with
  | zero =>
      show (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom
          = 𝟙 (S.resolutionDef17 0) ≫ S.resolutionDef20
      rw [Category.id_comp, aliveToBase_def]
  | succ j ih =>
      rw [totalToBase_succ, ← Category.assoc, S.transition_inl j, Category.assoc, ih,
        aliveDown_succ, Category.assoc]

theorem resolution_lemma6 (h : S.IsExtractionBlowup)
    (hc : S.CentersOverSing h) : S.ResolutionDef4 := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.resolutionDef9 i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.resolutionDef9 i).subschemeι ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) :=
    inferInstance
  have hcomap : (S.totalCenter i).comap (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)
      = S.resolutionDef9 i := by
    have hk := ker_comp_coprod_inl_comap_inl (Y := S.frozenTotal i) (S.resolutionDef9 i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.totalCenter i).comap
      (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i).base p
      ∈ (S.totalCenter i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ (S.rawSeq h).structMap i
      = S.resolutionDef10 i ≫ S.resolutionDef20 := by
    rw [← S.totalToBase_eq_rawSeq_structMap h i]
    exact S.inl_comp_totalToBase i
  have key : ((S.rawSeq h).structMap i).base
      ((coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i).base p)
      = (S.resolutionDef10 i ≫ S.resolutionDef20).base p :=
    congrArg (fun g : S.resolutionDef17 i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end ExtractSetup

end Hironaka

end
