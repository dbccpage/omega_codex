import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProper
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.ForMathlib.AffineOpens
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace Hironaka

theorem isNoetherian_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor

theorem isNoetherian_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact isNoetherian_of_locallyOfFiniteType e.inv

theorem isNoetherian_of_isBlowup {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : IsBlowup π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := blowupIsProper.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact isNoetherian_of_locallyOfFiniteType π

theorem IsBlowup.isNoetherian {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : IsBlowup π I) :
    AlgebraicGeometry.IsNoetherian X' :=
  isNoetherian_of_isBlowup h

instance instIsNoetherianAffineSpaceIdx (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (affineSpaceIdx k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact isNoetherian_of_iso
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm

theorem isNoetherian_blowupSeq_obj {X : Scheme.{u}} (B : BlowupSeq X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.obj i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact isNoetherian_of_iso B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @isNoetherian_of_isBlowup (B.obj n) (B.obj (n + 1)) (ih (le_of_lt hn)) _ _
      (B.isBlowup_blowupMap n hn)

instance BlowupSeq.instIsNoetherianTop {X : Scheme.{u}} (B : BlowupSeq X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.top :=
  isNoetherian_blowupSeq_obj B B.length le_rfl

theorem isNoetherian_extractLevel {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (i : ℕ)
    (hi : i ≤ S.len) :
    AlgebraicGeometry.IsNoetherian (S.level i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have : AlgebraicGeometry.IsNoetherian S.ambient :=
      instIsNoetherianAffineSpaceIdx k (ULift.{u, 0} (Fin S.dim))
    exact isNoetherian_of_iso S.ambientSeq.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < S.len := hi
    exact @isNoetherian_of_isBlowup (S.level n) (S.level (n + 1)) (ih (le_of_lt hn)) _ _
      (S.ambientSeq.isBlowup_blowupMap n hn)

theorem extractAmbientNoetherian (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    ExtractAmbientNoetherian A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _ i hi
  exact isNoetherian_extractLevel (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY) i hi

end Hironaka
