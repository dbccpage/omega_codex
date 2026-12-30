import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentSeq
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem gluingUnique_of_affineRule (R : AffineRule.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : BlowupSeq Y),
      ComesFromRule R k Y p B → ComesFromRule R k Y p B' → B.Equiv B' := by
  intro k hk hk0 Y p hft hqc hred B B' hB hB'
  obtain ⟨W, q, g, hAff, hRed, hFT, hQC, hEt, hSurj, hcomp⟩ :=
    exists_affine_etale_cover_of_reduced Y p
  have : AlgebraicGeometry.IsAffine W := hAff
  have : AlgebraicGeometry.IsReduced W := hRed
  have : AlgebraicGeometry.LocallyOfFiniteType q := hFT
  have : AlgebraicGeometry.QuasiCompact q := hQC
  have : AlgebraicGeometry.Etale g := hEt
  have : AlgebraicGeometry.Surjective g := hSurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => hSurj.surj y
  exact (hB W q g hcomp hs).descend (hB' W q g hcomp hs) (BlowupSeq.equiv_refl _)

end Hironaka

end
