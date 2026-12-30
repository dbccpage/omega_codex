import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Charts.SNCBlowup
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCEmpty
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

private theorem resolution_lemma33 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    S.ResolutionDef7 := by
  intro i hi
  exact S.princSeq.markedOrderReductionField1 i hi

private theorem levelsSmooth_of_setup {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    ∀ i, i ≤ S.len → AlgebraicGeometry.Smooth (S.levelStruct i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.ambientStruct := S.ambient_smooth
      rw [ExtractSetup.levelStruct_def, BlowupSeq.structMap_zero]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.len := hn
      have hsm0 : AlgebraicGeometry.Smooth (S.ambientSeq.structMap n ≫ S.ambientStruct) :=
        ih (Nat.le_of_lt hlt)
      have hZE : CoordinatesDef1 (S.ambientSeq.structMap n ≫ S.ambientStruct) (S.ambientSeq.center n)
          (S.princSeq.boundary n) := S.princSeq.markedOrderReductionField1 n hlt
      have hb : IsBlowup (S.ambientSeq.blowupMap n) (S.ambientSeq.center n) :=
        S.ambientSeq.isBlowup_blowupMap n hlt
      have hres := smooth_comp_of_isBlowup hZE hb
      rw [ExtractSetup.levelStruct_def, BlowupSeq.structMap_succ, Category.assoc]
      exact hres

private theorem resolution_lemma32 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    S.ResolutionDef6 := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.levelStruct 0) :=
        levelsSmooth_of_setup S 0 (Nat.zero_le _)
      have h0 : S.boundary 0 = ([] : List (S.level 0).IdealSheafData) := by
        rw [ExtractSetup.boundary_def, MarkedSeq.boundary_zero]
        rfl
      rw [h0]
      exact coordinates_lemma29 (S.levelStruct 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.len := hn
      have : AlgebraicGeometry.IsNoetherian (S.level (n + 1)) :=
        isNoetherian_extractLevel S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.level (n + 1)) := inferInstance
      have hE : CoordinatesDef2 (S.ambientSeq.structMap n ≫ S.ambientStruct)
          (S.princSeq.boundary n) := ih (Nat.le_of_lt hlt)
      have hZE : CoordinatesDef1 (S.ambientSeq.structMap n ≫ S.ambientStruct) (S.ambientSeq.center n)
          (S.princSeq.boundary n) := S.princSeq.markedOrderReductionField1 n hlt
      have hb : IsBlowup (S.ambientSeq.blowupMap n) (S.ambientSeq.center n) :=
        S.ambientSeq.isBlowup_blowupMap n hlt
      have hres := charts_lemma8
        (S.ambientSeq.structMap n ≫ S.ambientStruct) (S.ambientSeq.blowupMap n)
        (S.ambientSeq.center n) (S.princSeq.boundary n) hb hE hZE
      rw [ExtractSetup.levelStruct_def, BlowupSeq.structMap_succ, Category.assoc,
        ExtractSetup.boundary_def, S.princSeq.boundary_succ n hlt]
      exact hres

theorem resolution_lemma3 (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    ResolutionDef3 A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  exact resolution_lemma33 (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)

theorem affineLevelsSmooth (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    AffineLevelsSmooth A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  exact levelsSmooth_of_setup (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)

theorem resolution_lemma2 (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    ResolutionDef2 A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  exact resolution_lemma32 (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)

end Hironaka

end
