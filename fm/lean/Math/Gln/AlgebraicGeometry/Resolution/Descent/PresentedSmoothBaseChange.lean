import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AmbientSmoothPullback
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentSeq
import Gln.AlgebraicGeometry.Resolution.Descent.GoodChart
import Gln.AlgebraicGeometry.Resolution.Descent.PresentedChartDescent
import Gln.AlgebraicGeometry.Resolution.Descent.PresentedSelection
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackSeqEquiv
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackTrans
import Gln.AlgebraicGeometry.Resolution.Descent.StrictPullbackCriterion
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem isPullbackSeq_presentedChart_of_smooth (E : EmbeddedRule.{u}) (C : PresentedSelection.{u})
    (hinv : E.IsGoodDatumInvariant) (hsbc : E.IsSmoothAmbientCompatible)
    (hprop : E.HasProperCenters)
    (hS : SmoothPullbackAmbientChart.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → CoordinatesDef2 q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) (pV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    [AlgebraicGeometry.LocallyOfFiniteType pV] [AlgebraicGeometry.QuasiCompact pV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ pY = pV) :
    IsPullbackSeq u (E k V pV (C.sel k V pV)) (E k Y pY (C.sel k Y pY)) := by
  obtain ⟨V'', pV'', c, hV''aff, hV''red, hV''ft, hV''qc, hcet, hcsurj, hcpV,
      ⟨G', f, hG'pres, hfsm, hfcomp, hfpb⟩, ⟨H', g, hH'pres, hgsm, hgcomp, hgpb⟩⟩ :=
    exists_presented_cover_and_charts_of_smooth hS hsm k (fun A q hq => hsnc k A q hq)
      Y V pY pV (C.sel k Y pY) (C.pres k Y pY) (C.sel k V pV) (C.pres k V pV) u r hu
  have := hV''aff
  have := hV''red
  have := hV''ft
  have := hV''qc
  have := hcet
  have := hcsurj
  have := hfsm
  have := hgsm
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : IsPullbackSeq (c ≫ u) (E k V'' pV'' G') (E k Y pY (C.sel k Y pY)) :=
    hsbc k Y V'' pY pV'' (C.sel k Y pY) G' f (c ≫ u) hfcomp hfpb
  have s2 : IsPullbackSeq c (E k V'' pV'' H') (E k V pV (C.sel k V pV)) :=
    hsbc k V V'' pV pV'' (C.sel k V pV) H' g c hgcomp hgpb
  have heq : (E k V'' pV'' G').Equiv (E k V'' pV'' H') :=
    hinv k V'' pV'' G' H' hG'pres.some hH'pres.some
  have s2' : IsStrictPullbackSeq c (E k V'' pV'' H') (E k V pV (C.sel k V pV)) :=
    s2.isStrictPullbackSeq_of_surjective
      (fun i hi => hprop k V pV (C.sel k V pV) i hi)
  have hBu : IsStrictPullbackSeq u ((E k Y pY (C.sel k Y pY)).baseChangeSeq u)
      (E k Y pY (C.sel k Y pY)) :=
    isStrictPullbackSeq_baseChangeSeq (E k Y pY (C.sel k Y pY)) u
  have hB' : IsPullbackSeq u ((E k Y pY (C.sel k Y pY)).baseChangeSeq u).prune
      (E k Y pY (C.sel k Y pY)) := hBu.prune_isPullbackSeq
  have hCc : IsStrictPullbackSeq c
      ((((E k Y pY (C.sel k Y pY)).baseChangeSeq u).prune).baseChangeSeq c)
      (((E k Y pY (C.sel k Y pY)).baseChangeSeq u).prune) :=
    isStrictPullbackSeq_baseChangeSeq
      (((E k Y pY (C.sel k Y pY)).baseChangeSeq u).prune) c
  have hC : IsPullbackSeq (c ≫ u)
      ((((E k Y pY (C.sel k Y pY)).baseChangeSeq u).prune).baseChangeSeq c)
      (E k Y pY (C.sel k Y pY)) := hB'.comp_strictPullback hCc
  have heq2 : (E k V'' pV'' G').Equiv
      ((((E k Y pY (C.sel k Y pY)).baseChangeSeq u).prune).baseChangeSeq c) := s1.equiv hC
  have hdesc : (E k V pV (C.sel k V pV)).Equiv
      (((E k Y pY (C.sel k Y pY)).baseChangeSeq u).prune) :=
    IsStrictPullbackSeq.descend s2' hCc (heq.symm.trans heq2)
  exact hB'.of_equiv hdesc.symm

theorem isOpenImmersionCompatible_toAffineRule_of_presented (E : EmbeddedRule.{u})
    (C : PresentedSelection.{u})
    (hinv : E.IsGoodDatumInvariant) (hsbc : E.IsSmoothAmbientCompatible)
    (hprop : E.HasProperCenters)
    (hS : SmoothPullbackAmbientChart.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → CoordinatesDef2 q []) :
    IsOpenImmersionCompatible (E.toAffineRule C.sel) := by
  intro k _ _ Y V pY pV _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact isPullbackSeq_presentedChart_of_smooth E C hinv hsbc hprop hS hsm hsnc k Y V pY pV
    φ 0 hφ

theorem isEtaleCoverCompatible_toAffineRule_of_presented (E : EmbeddedRule.{u})
    (C : PresentedSelection.{u})
    (hinv : E.IsGoodDatumInvariant) (hsbc : E.IsSmoothAmbientCompatible)
    (hprop : E.HasProperCenters)
    (hS : SmoothPullbackAmbientChart.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (hsnc : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → CoordinatesDef2 q []) :
    IsEtaleCoverCompatible (E.toAffineRule C.sel) := by
  intro k _ _ Y W pY pW _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : IsPullbackSeq φ (E k W pW (C.sel k W pW)) (E k Y pY (C.sel k Y pY)) :=
    isPullbackSeq_presentedChart_of_smooth E C hinv hsbc hprop hS hsm hsnc k Y W pY pW
      φ 0 hφ
  exact hpb.isStrictPullbackSeq_of_surjective
    (fun i hi => hprop k Y pY (C.sel k Y pY) i hi)

end Hironaka

end
