import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProper
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackSeqEquiv
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PrunePushforward
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PushforwardComp
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PushforwardFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.PushforwardUnique
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace Hironaka

theorem ambientTower_flatBaseChange_strict
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : BlowupData S) (s' : BlowupData S')
    (hs : s.ProperCenters) (hs' : s'.ProperCenters)
    (hpb : IsStrictPullbackSeq h' s'.toSeq s.toSeq) :
    IsStrictPullbackSeq h (ambientTower ι' s' hres hno hs').toSeq
      (ambientTower ι s hres hno hs).toSeq := by
  have hstrict : IsStrictPullbackSeq h
      (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h)
      ((ambientTower ι s hres hno hs).toSeq) :=
    isStrictPullbackSeq_baseChangeSeq ((ambientTower ι s hres hno hs).toSeq) h
  have hN : ∀ i : ℕ, i ≤ ((ambientTower ι s hres hno hs).toSeq).length →
      AlgebraicGeometry.IsLocallyNoetherian (((ambientTower ι s hres hno hs).toSeq).obj i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((ambientTower ι s hres hno hs).toSeq).obj i) :=
      isNoetherian_ambientTower_obj ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h).obj i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h).obj i) :=
      isNoetherian_blowupSeq_obj
        (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h) i hi
    infer_instance
  have hpushTb : IsPushforwardSeq ι' s'.toSeq
      (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h) :=
    IsPushforwardSeq.flatBaseChange ι ι' h h' hsq s.toSeq
      ((ambientTower ι s hres hno hs).toSeq) s'.toSeq
      (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h) hN hN'
      (isPushforwardSeq_ambientTower ι s hres hno hs) hpb hstrict
  have hequiv : ((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h)).Equiv
      ((ambientTower ι' s' hres hno hs').toSeq) :=
    IsPushforwardSeq.equiv_unique ι' hpushTb
      (isPushforwardSeq_ambientTower ι' s' hres hno hs')
  exact IsStrictPullbackSeq.equiv_upper hstrict hequiv

theorem ambientTower_flatBaseChange_prune
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : BlowupData S) (s' : BlowupData S')
    (hs : s.ProperCenters) (hs' : s'.ProperCenters)
    (hpb : IsPullbackSeq h' s'.toSeq s.toSeq) :
    IsPullbackSeq h (ambientTower ι' s' hres hno hs').toSeq
      (ambientTower ι s hres hno hs).toSeq := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have hUstrict : IsStrictPullbackSeq h' (s.toSeq.baseChangeSeq h') s.toSeq :=
    isStrictPullbackSeq_baseChangeSeq s.toSeq h'
  have hstrict : IsStrictPullbackSeq h
      (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h)
      ((ambientTower ι s hres hno hs).toSeq) :=
    isStrictPullbackSeq_baseChangeSeq ((ambientTower ι s hres hno hs).toSeq) h
  have hN : ∀ i : ℕ, i ≤ ((ambientTower ι s hres hno hs).toSeq).length →
      AlgebraicGeometry.IsLocallyNoetherian (((ambientTower ι s hres hno hs).toSeq).obj i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((ambientTower ι s hres hno hs).toSeq).obj i) :=
      isNoetherian_ambientTower_obj ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h).obj i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h).obj i) :=
      isNoetherian_blowupSeq_obj
        (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h) i hi
    infer_instance
  have hpushTb : IsPushforwardSeq ι' (s.toSeq.baseChangeSeq h')
      (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h) :=
    IsPushforwardSeq.flatBaseChange ι ι' h h' hsq s.toSeq
      ((ambientTower ι s hres hno hs).toSeq) (s.toSeq.baseChangeSeq h')
      (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h) hN hN'
      (isPushforwardSeq_ambientTower ι s hres hno hs) hUstrict hstrict
  have hpushPrune : IsPushforwardSeq ι' (s.toSeq.baseChangeSeq h').prune
      ((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h)).prune :=
    isPushforwardSeq_prune ι' (s.toSeq.baseChangeSeq h')
      (((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h) hN' hpushTb
  have heq : ((s.toSeq.baseChangeSeq h').prune).Equiv s'.toSeq :=
    IsPullbackSeq.equiv hUstrict.prune_isPullbackSeq hpb
  have hpush' : IsPushforwardSeq ι' s'.toSeq
      ((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h)).prune :=
    IsPushforwardSeq.of_equiv_source ι' heq hpushPrune
  have hequivT : (((((ambientTower ι s hres hno hs).toSeq).baseChangeSeq h)).prune).Equiv
      ((ambientTower ι' s' hres hno hs').toSeq) :=
    IsPushforwardSeq.equiv_unique ι' hpush'
      (isPushforwardSeq_ambientTower ι' s' hres hno hs')
  exact IsPullbackSeq.of_equiv hstrict.prune_isPullbackSeq hequivT

end Hironaka
