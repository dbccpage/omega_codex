import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.CertificateBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRule
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

abbrev seqTop (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    T.Seq :=
  ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).toMarkedData
      T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq

abbrev seqPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    T.Seq :=
  ((BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).toMarkedData
      T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq

end DivisorRedStep

structure DivisorRedShapeFacts (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) : Prop where
  isOpen_preimage_preIdeal :
    ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((DivisorRedStep.preIdeal T j hj).support : Set ↥T.scheme))
  ker_pushedEmb_zero_top :
    ∀ (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (DivisorRedStep.lowerTop T j hj).Seq)
      (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
      (hmk : (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
          (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
            T.structMap T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (DivisorRedStep.seqTop hres hno T j hj s hpr hmk).isoZero.hom
  ker_pushedEmb_zero_pre :
    ∀ (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
      (s : (DivisorRedStep.lowerPre T j hj).Seq)
      (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
      (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
          (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
            (DivisorRedStep.lowerBdryPre T j hj) s hpr)).IsMarked
            T.structMap T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
            (DivisorRedStep.lowerBdryPre T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (DivisorRedStep.seqPre hres hno T j hj hb s hpr hmk).isoZero.hom).comap
          ((DivisorRedStep.seqPre hres hno T j hj hb s hpr hmk).blowupMap 0)
  isSmoothDivisor_boundary_comap :
    ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.Seq),
      IsSmoothDivisor (S.stageMap 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  boundaryLocus_subset_top :
    ∀ (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (DivisorRedStep.lowerTop T j hj).Seq)
      (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
      (hmk : (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
          (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
            T.structMap T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundaryLocus t ⊆
          ⇑(DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealTop T)
              (DivisorRedStep.lowerBdryTop T) s hpr t) ⁻¹'
            ((DivisorRedStep.seqTop hres hno T j hj s hpr hmk).otherBoundaryLocus j t)
  boundaryLocus_subset_pre :
    ∀ (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
      (s : (DivisorRedStep.lowerPre T j hj).Seq)
      (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
      (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
          (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
            (DivisorRedStep.lowerBdryPre T j hj) s hpr)).IsMarked
            T.structMap T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundaryLocus t ⊆
          ⇑(DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) s hpr t) ⁻¹'
            ((DivisorRedStep.seqPre hres hno T j hj hb s hpr hmk).otherBoundaryLocus j (t + 1))
  one_le_mult : ∀ T : MarkedTriple.{u}, T.Valid → 1 ≤ T.mult
  isSmoothDivisor_ker_top :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
      ∀ (j : ℕ) (hj : j < T.boundary.length), DivisorRedStep.preIdeal T j hj = ⊤ →
        (DivisorRedStep.lowerTop T j hj).Valid →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerTop T j hj).Seq)
          (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
          (hmk : (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
              (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
                T.structMap T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsSmoothDivisor ((DivisorRedStep.seqTop hres hno T j hj s hpr hmk).stageMap t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealTop T)
                (DivisorRedStep.lowerBdryTop T) s hpr t))
  isSmoothDivisor_ker_pre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
      ∀ (j : ℕ) (hj : j < T.boundary.length), DivisorRedStep.preIdeal T j hj ≠ ⊤ →
        ∀ (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)),
        (DivisorRedStep.lowerPre T j hj).Valid →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerPre T j hj).Seq)
          (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
          (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
              (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
                (DivisorRedStep.lowerBdryPre T j hj) s hpr)).IsMarked
                T.structMap T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsSmoothDivisor ((DivisorRedStep.seqPre hres hno T j hj hb s hpr hmk).stageMap (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
                (DivisorRedStep.lowerBdryPre T j hj) s hpr t))
  stageMap_eq_top :
    ∀ (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (DivisorRedStep.lowerTop T j hj).Seq)
      (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
      (hmk : (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
          (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
            T.structMap T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.stageMap t =
          DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealTop T)
              (DivisorRedStep.lowerBdryTop T) s hpr t ≫
            (DivisorRedStep.seqTop hres hno T j hj s hpr hmk).stageMap t
  stageMap_eq_pre :
    ∀ (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
      (s : (DivisorRedStep.lowerPre T j hj).Seq)
      (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
      (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
          (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
            (DivisorRedStep.lowerBdryPre T j hj) s hpr)).IsMarked
            T.structMap T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.stageMap t =
          DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) s hpr t ≫
            (DivisorRedStep.seqPre hres hno T j hj hb s hpr hmk).stageMap (t + 1)
  support_imageIdeal_subset_ker :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((imageIdeal f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  support_preIdeal_subset_boundary :
    ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((DivisorRedStep.preIdeal T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def ShapeGoal (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.Seq) : Prop :=
  ∃ (D : (t : ℕ) → (S.obj t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, IsSmoothDivisor (S.stageMap t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.obj t)) ⊆ ((D t).support : Set ↥(S.obj t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.obj 0)))) ∧
      D 1 = (D 0).comap (S.blowupMap 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = strictTransform (S.blowupMap t) (S.center t) (D t)) ∧
    (coSupport S.finalIdeal T.mult ∩ ((D S.length).support : Set ↥(S.obj S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.otherBoundaryLocus j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        PrincCert (D t).subscheme ((D t).subschemeι ≫ S.stageMap t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.otherBoundaryLocus j t)
          ((S.center t).comap (D t).subschemeι))

private theorem shapeGoal_false {T : MarkedTriple.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.Seq) (len : ℕ) (D : (t : ℕ) → (S.obj t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, IsSmoothDivisor (S.stageMap t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.obj t)) ⊆ ((D t).support : Set ↥(S.obj t)))
    (h5 : ∀ t < len, D (t + 1) = strictTransform (S.blowupMap t) (S.center t) (D t))
    (h6 : coSupport (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.obj len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.otherBoundaryLocus j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        PrincCert (D t).subscheme ((D t).subschemeι ≫ S.stageMap t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.otherBoundaryLocus j t)
          ((S.center t).comap (D t).subschemeι)) :
    ShapeGoal T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun hbb => Bool.noConfusion hbb, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [MarkedBlowupSeq.finalIdeal_eq]
  exact h6

private theorem shapeGoal_true {T : MarkedTriple.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.Seq) (len : ℕ) (hlen : S.length = len + 1)
    (D0 : (S.obj 0).IdealSheafData) (Dd : (t : ℕ) → (S.obj (t + 1)).IdealSheafData)
    (h1a : IsSmoothDivisor (S.stageMap 0) D0)
    (h1b : ∀ t ≤ len, IsSmoothDivisor (S.stageMap (t + 1)) (Dd t))
    (h2 : D0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.obj 0)) ⊆ (D0.support : Set ↥(S.obj 0)))
    (h3b : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.obj (t + 1))) ⊆
        ((Dd t).support : Set ↥(S.obj (t + 1))))
    (h4 : IsOpen (⇑D0.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.obj 0))))
    (h4' : Dd 0 = D0.comap (S.blowupMap 0))
    (h5 : ∀ t < len, Dd (t + 1) =
        strictTransform (S.blowupMap (t + 1)) (S.center (t + 1)) (Dd t))
    (h6 : coSupport (S.ideal (len + 1)) T.mult ∩
        ((Dd len).support : Set ↥(S.obj (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (Dd t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(Dd t).subscheme,
            (Dd t).subschemeι x ∉ S.otherBoundaryLocus j (t + 1) →
              ∃ V : (Dd t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (Dd t).subschemeι).comap V.ι) ∧
        PrincCert (Dd t).subscheme ((Dd t).subschemeι ≫ S.stageMap (t + 1)) J T.mult
          (⇑(Dd t).subschemeι ⁻¹' S.otherBoundaryLocus j (t + 1))
          ((S.center (t + 1)).comap (Dd t).subschemeι)) :
    ShapeGoal T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.obj t).IdealSheafData) D0
      (fun t' _ => Dd t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact h1a
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact h3b t (by omega)
  · intro _
    refine ⟨?_, h4, h4'⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [MarkedBlowupSeq.finalIdeal_eq, hlen]
    exact h6
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem comap_imageIdeal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (imageIdeal f I).comap f = I :=
  comap_pushforward_of_isClosedImmersion f I

private theorem coSupport_comap_iso_eq_empty {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : coSupport I m = (∅ : Set ↥Y)) :
    coSupport (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [coSupport_comap_iso, h, Set.preimage_empty]

private theorem exists_princCert_ker_of_isClosedImmersion {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (MemY : Set ↥Y)
    (IY ZY : Y.IdealSheafData)
    (hp : pX = f ≫ pY)
    (hMem : Mem ⊆ ⇑f ⁻¹' MemY)
    (hIY : IY.comap f = I)
    (hZY : ZY = imageIdeal f Z)
    (hnz : NonzeroOnComponents I)
    (hcert : PrincCert X pX I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      NonzeroOnComponents J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ MemY →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (IY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      PrincCert (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ pY) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' MemY)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ pY =
      (kerSubschemeIso f).hom ≫ pX := by
    rw [hp, ← Category.assoc, kerSubschemeIso_hom_comp]
  have hid : I.comap (kerSubschemeIso f).hom =
      IY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← kerSubschemeIso_hom_comp f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (kerSubschemeIso f).hom,
    nonzeroOnComponents_comap_of_iso (kerSubschemeIso f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) hid
  · have hcert1 := PrincCert.iso_transport_of_eq (kerSubschemeIso f) hpe hcert
    have hsub : ⇑(kerSubschemeIso f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' MemY := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := hMem hx
      rw [Set.mem_preimage] at h2
      have hb0 : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(kerSubschemeIso f).hom x) := by
        rw [← kerSubschemeIso_hom_comp f]
        simp
      rw [Set.mem_preimage, hb0]
      exact h2
    have hZe : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (kerSubschemeIso f).hom := by
      rw [hZY, ← kerSubschemeIso_hom_comp f, Scheme.IdealSheafData.comap_comp,
        comap_imageIdeal f Z]
    rw [hZe]
    exact princCert_mono_memory hsub hcert1

private theorem shapeGoal_of_coSupport_empty {T : MarkedTriple.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.Seq) (hlen : S.length = 0)
    (hsm : IsSmoothDivisor (S.stageMap 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ShapeGoal T j hj S := by
  refine shapeGoal_false j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.obj t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact hsm
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : coSupport (S.ideal 0) T.mult = (∅ : Set ↥(S.obj 0)) := by
      rw [MarkedBlowupSeq.ideal_zero]
      exact coSupport_comap_iso_eq_empty S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem ker_pushedEmb_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (DivisorRedStep.lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj I₀ E₀ s hpr
          (t + 1)) =
      strictTransform
        ((DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj I₀ E₀ s hpr).map t)
        ((DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (MarkedBlowupData.ofMarkedSeq s).toBlowupData.length := by
    rw [show (MarkedBlowupData.ofMarkedSeq s).toBlowupData.length = s.length from
      MarkedBlowupData.ofMarkedSeq_length s]
    exact ht
  exact ker_ambientEmb_succ (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres blowupOfNoetherianIsNoetherian hpr t hlt

private def divisorTop (hres : BlowupRestrictsToClosedSubscheme.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    ((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).obj
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr t)

private theorem length_seqTop (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    (DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).length =
      s.length :=
  DivisorRedStep.pushed_length hres blowupOfNoetherianIsNoetherian T j hj
    (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr

private theorem isSmoothDivisor_divisorTop (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorRedStep.preIdeal T j hj = ⊤)
    (hvl : (DivisorRedStep.lowerTop T j hj).Valid)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothDivisor
        ((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).stageMap t)
        (divisorTop hres T j hj s hpr hmk t) :=
  hshape.isSmoothDivisor_ker_top T hV hO hD j hj htop hvl s hpr hmk

private theorem divisorTop_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    divisorTop hres T j hj s hpr hmk 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
          hmk).isoZero.hom :=
  hshape.ker_pushedEmb_zero_top T j hj s hpr hmk

private theorem center_seqTop (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).center t =
      imageIdeal (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr t)
        (s.center t) :=
  DivisorRedStep.pushed_center_eq_imageIdeal_pushedEmb hres blowupOfNoetherianIsNoetherian
    T j hj (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr t

private theorem support_center_seqTop_subset (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
          hmk).center t).support :
        Set ↥((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
          hmk).obj t)) ⊆
      ((divisorTop hres T j hj s hpr hmk t).support :
        Set ↥((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
          hmk).obj t)) := by
  have := DivisorRedStep.isClosedImmersion_pushedEmb_of_properCenters hres
    blowupOfNoetherianIsNoetherian T j hj (DivisorRedStep.lowerIdealTop T)
    (DivisorRedStep.lowerBdryTop T) s hpr t
  rw [center_seqTop hres T j hj s hpr hmk t]
  exact hshape.support_imageIdeal_subset_ker _ _
    (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr t) (s.center t)

private theorem divisorTop_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      divisorTop hres T j hj s hpr hmk (t + 1) =
        strictTransform
          (((DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s
                hpr).toMarkedData T.structMap T.ideal T.mult T.boundary
              hmk).toMarkedSeq.blowupMap t)
          (((DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s
                hpr).toMarkedData T.structMap T.ideal T.mult T.boundary
              hmk).toMarkedSeq.center t)
          (divisorTop hres T j hj s hpr hmk t) := by
  intro t ht
  rw [MarkedBlowupData.toMarkedSeq_blowupMap, MarkedBlowupData.toMarkedSeq_center]
  exact ker_pushedEmb_succ hres T j hj (DivisorRedStep.lowerIdealTop T)
    (DivisorRedStep.lowerBdryTop T) s hpr t ht

private theorem coSupport_inter_divisorTop_eq_empty
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorRedStep.preIdeal T j hj = ⊤)
    (hvl : (DivisorRedStep.lowerTop T j hj).Valid)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary)
    (hfin : coSupport (s.ideal s.length) T.mult = ∅) :
    coSupport
        ((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).ideal
          s.length) T.mult ∩
      ((divisorTop hres T j hj s hpr hmk s.length).support :
        Set ↥((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
          hmk).obj s.length)) = ∅ :=
  hfacts.coSupport_inter_ker_eq_empty_top T hV hO hD j hj htop hvl s hpr hfin

private theorem exists_princCert_divisorTop (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorRedStep.preIdeal T j hj = ⊤)
    (hvl : (DivisorRedStep.lowerTop T j hj).Valid)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincCert (s.obj t) (s.stageMap t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (divisorTop hres T j hj s hpr hmk t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(divisorTop hres T j hj s hpr hmk t).subscheme,
            (divisorTop hres T j hj s hpr hmk t).subschemeι x ∉
                (DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
                  hmk).otherBoundaryLocus j t →
              ∃ V : (divisorTop hres T j hj s hpr hmk t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
                      hmk).ideal t).comap
                    (divisorTop hres T j hj s hpr hmk t).subschemeι).comap V.ι) ∧
        PrincCert (divisorTop hres T j hj s hpr hmk t).subscheme
          ((divisorTop hres T j hj s hpr hmk t).subschemeι ≫
            (DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
              hmk).stageMap t) J T.mult
          (⇑(divisorTop hres T j hj s hpr hmk t).subschemeι ⁻¹'
            (DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
              hmk).otherBoundaryLocus j t)
          (((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
            hmk).center t).comap (divisorTop hres T j hj s hpr hmk t).subschemeι) := by
  intro t ht
  have := DivisorRedStep.isClosedImmersion_pushedEmb_of_properCenters hres
    blowupOfNoetherianIsNoetherian T j hj (DivisorRedStep.lowerIdealTop T)
    (DivisorRedStep.lowerBdryTop T) s hpr t
  exact exists_princCert_ker_of_isClosedImmersion
    (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr t)
    (s.stageMap t)
    ((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).stageMap t)
    (s.ideal t) (s.center t) T.mult (s.boundaryLocus t)
    ((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr
      hmk).otherBoundaryLocus j t)
    ((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).ideal t)
    ((DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk).center t)
    (hshape.stageMap_eq_top T j hj s hpr hmk t)
    (hshape.boundaryLocus_subset_top T j hj s hpr hmk t ht)
    (hfacts.comap_ctrlIdeal_top T hV hO hD j hj htop hvl s hpr t (le_of_lt ht))
    (center_seqTop hres T j hj s hpr hmk t)
    (MarkedBlowupSeq.nonzeroOnComponents_ideal effectiveCartierNoComponent hvl s t (le_of_lt ht))
    (hcert t ht)

private theorem shapeGoal_seqTop (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorRedStep.preIdeal T j hj = ⊤)
    (hvl : (DivisorRedStep.lowerTop T j hj).Valid)
    (s : (DivisorRedStep.lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincCert (s.obj t) (s.stageMap t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t))
    (hfin : coSupport (s.ideal s.length) T.mult = ∅) :
    ShapeGoal T j hj
      (DivisorRedStep.seqTop hres blowupOfNoetherianIsNoetherian T j hj s hpr hmk) :=
  shapeGoal_false j hj _ s.length (divisorTop hres T j hj s hpr hmk)
    (length_seqTop hres T j hj s hpr hmk)
    (isSmoothDivisor_divisorTop hres hshape T hV hO hD j hj htop hvl s hpr hmk)
    (divisorTop_zero hres hshape T j hj s hpr hmk)
    (fun t _ => support_center_seqTop_subset hres hshape T j hj s hpr hmk t)
    (divisorTop_succ hres T j hj s hpr hmk)
    (coSupport_inter_divisorTop_eq_empty hres hfacts T hV hO hD j hj htop hvl s hpr hmk hfin)
    (exists_princCert_divisorTop hres hfacts hshape T hV hO hD j hj htop hvl s hpr hmk hcert)

private def divisorPre (hres : BlowupRestrictsToClosedSubscheme.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk).obj
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr t)

private theorem length_seqPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (DivisorRedStep.pushed_length hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr)

private theorem isoZero_seqPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk).isoZero =
      Iso.refl T.scheme :=
  BlowupData.prepend_isoZero (DivisorRedStep.preIdeal T j hj) hb
    (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr)

private theorem center_seqPre_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk).center 0 =
      DivisorRedStep.preIdeal T j hj :=
  BlowupData.prepend_center_zero (DivisorRedStep.preIdeal T j hj) hb
    (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr)

private theorem comap_boundary_isoZero_seqPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (isoZero_seqPre hres T j hj hb s hpr hmk)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem support_center_seqPre_zero_subset (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).center 0).support :
        Set ↥((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).obj 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
            hmk).isoZero.hom).support) :
        Set ↥((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).obj 0)) := by
  rw [center_seqPre_zero hres T j hj hb s hpr hmk,
    comap_boundary_isoZero_seqPre hres T j hj hb s hpr hmk]
  exact hshape.support_preIdeal_subset_boundary T hV j hj

private theorem isOpen_preimage_support_center_seqPre_zero
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).isoZero.hom).subschemeι ⁻¹'
      ((((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).center 0).support) :
        Set ↥((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).obj 0))) := by
  rw [center_seqPre_zero hres T j hj hb s hpr hmk,
    comap_boundary_isoZero_seqPre hres T j hj hb s hpr hmk]
  exact hshape.isOpen_preimage_preIdeal T hV j hj

private theorem center_seqPre_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
        hmk).center (t + 1) =
      imageIdeal (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
        (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr t)
        (s.center t) :=
  DivisorRedStep.pushed_center_eq_imageIdeal_pushedEmb hres blowupOfNoetherianIsNoetherian
    T j hj (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr t

private theorem support_center_seqPre_subset (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).center (t + 1)).support :
        Set ↥((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).obj (t + 1))) ⊆
      ((divisorPre hres T j hj hb s hpr hmk t).support :
        Set ↥((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).obj (t + 1))) := by
  have := DivisorRedStep.isClosedImmersion_pushedEmb_of_properCenters hres
    blowupOfNoetherianIsNoetherian T j hj (DivisorRedStep.lowerIdealPre T j hj)
    (DivisorRedStep.lowerBdryPre T j hj) s hpr t
  rw [center_seqPre_succ hres T j hj hb s hpr hmk t]
  exact hshape.support_imageIdeal_subset_ker _ _
    (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr t)
    (s.center t)

private theorem ker_pushedEmb_succ_prepend (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
            (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr
            (t + 1)) =
        strictTransform
          ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
              (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                (DivisorRedStep.lowerIdealPre T j hj)
                (DivisorRedStep.lowerBdryPre T j hj) s hpr)).map (t + 1))
          ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
              (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                (DivisorRedStep.lowerIdealPre T j hj)
                (DivisorRedStep.lowerBdryPre T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
              (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr
              t)) := by
  intro t ht
  rw [BlowupData.prepend_map_succ, BlowupData.prepend_center_succ]
  exact ker_pushedEmb_succ hres T j hj (DivisorRedStep.lowerIdealPre T j hj)
    (DivisorRedStep.lowerBdryPre T j hj) s hpr t ht

private theorem divisorPre_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      divisorPre hres T j hj hb s hpr hmk (t + 1) =
        strictTransform
          (((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                  (DivisorRedStep.lowerIdealPre T j hj)
                  (DivisorRedStep.lowerBdryPre T j hj) s hpr)).toMarkedData
              T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq.blowupMap (t + 1))
          (((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
                  (DivisorRedStep.lowerIdealPre T j hj)
                  (DivisorRedStep.lowerBdryPre T j hj) s hpr)).toMarkedData
              T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq.center (t + 1))
          (divisorPre hres T j hj hb s hpr hmk t) := by
  intro t ht
  rw [MarkedBlowupData.toMarkedSeq_blowupMap, MarkedBlowupData.toMarkedSeq_center]
  exact ker_pushedEmb_succ_prepend hres T j hj hb s hpr t ht

private theorem isSmoothDivisor_divisorPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorRedStep.preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (hvl : (DivisorRedStep.lowerPre T j hj).Valid)
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothDivisor
        ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).stageMap (t + 1))
        (divisorPre hres T j hj hb s hpr hmk t) :=
  hshape.isSmoothDivisor_ker_pre T hV hO hD j hj hne hb hvl s hpr hmk

private theorem divisorPre_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    divisorPre hres T j hj hb s hpr hmk 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
            hmk).isoZero.hom).comap
        ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).blowupMap 0) :=
  hshape.ker_pushedEmb_zero_pre T j hj hb s hpr hmk

private theorem coSupport_inter_divisorPre_eq_empty
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorRedStep.preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (hvl : (DivisorRedStep.lowerPre T j hj).Valid)
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary)
    (hfin : coSupport (s.ideal s.length) T.mult = ∅) :
    coSupport
        ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).ideal (s.length + 1)) T.mult ∩
      ((divisorPre hres T j hj hb s hpr hmk s.length).support :
        Set ↥((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
          hmk).obj (s.length + 1))) = ∅ :=
  hfacts.coSupport_inter_ker_eq_empty_pre T hV hO hD j hj hne hb hvl s hpr hfin

private theorem exists_princCert_divisorPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorRedStep.preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (hvl : (DivisorRedStep.lowerPre T j hj).Valid)
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincCert (s.obj t) (s.stageMap t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (divisorPre hres T j hj hb s hpr hmk t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(divisorPre hres T j hj hb s hpr hmk t).subscheme,
            (divisorPre hres T j hj hb s hpr hmk t).subschemeι x ∉
                (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
                  hmk).otherBoundaryLocus j (t + 1) →
              ∃ V : (divisorPre hres T j hj hb s hpr hmk t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
                      hmk).ideal (t + 1)).comap
                    (divisorPre hres T j hj hb s hpr hmk t).subschemeι).comap V.ι) ∧
        PrincCert (divisorPre hres T j hj hb s hpr hmk t).subscheme
          ((divisorPre hres T j hj hb s hpr hmk t).subschemeι ≫
            (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
              hmk).stageMap (t + 1)) J T.mult
          (⇑(divisorPre hres T j hj hb s hpr hmk t).subschemeι ⁻¹'
            (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
              hmk).otherBoundaryLocus j (t + 1))
          (((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
            hmk).center (t + 1)).comap
              (divisorPre hres T j hj hb s hpr hmk t).subschemeι) := by
  intro t ht
  have := DivisorRedStep.isClosedImmersion_pushedEmb_of_properCenters hres
    blowupOfNoetherianIsNoetherian T j hj (DivisorRedStep.lowerIdealPre T j hj)
    (DivisorRedStep.lowerBdryPre T j hj) s hpr t
  exact exists_princCert_ker_of_isClosedImmersion
    (DivisorRedStep.pushedEmb hres blowupOfNoetherianIsNoetherian T j hj
      (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr t)
    (s.stageMap t)
    ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
      hmk).stageMap (t + 1))
    (s.ideal t) (s.center t) T.mult (s.boundaryLocus t)
    ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
      hmk).otherBoundaryLocus j (t + 1))
    ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
      hmk).ideal (t + 1))
    ((DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr
      hmk).center (t + 1))
    (hshape.stageMap_eq_pre T j hj hb s hpr hmk t)
    (hshape.boundaryLocus_subset_pre T j hj hb s hpr hmk t ht)
    (hfacts.comap_ctrlIdeal_pre T hV hO hD j hj hne hb hvl s hpr t (le_of_lt ht))
    (center_seqPre_succ hres T j hj hb s hpr hmk t)
    (MarkedBlowupSeq.nonzeroOnComponents_ideal effectiveCartierNoComponent hvl s t (le_of_lt ht))
    (hcert t ht)

private theorem shapeGoal_seqPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hO : T.OrderBounded) (hD : T.DBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorRedStep.preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj))
    (hvl : (DivisorRedStep.lowerPre T j hj).Valid)
    (s : (DivisorRedStep.lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
        (DivisorRedStep.pushed hres blowupOfNoetherianIsNoetherian T j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincCert (s.obj t) (s.stageMap t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t))
    (hfin : coSupport (s.ideal s.length) T.mult = ∅) :
    ShapeGoal T j hj
      (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk) :=
  shapeGoal_true j hj _ s.length (length_seqPre hres T j hj hb s hpr hmk)
    ((T.boundary.get ⟨j, hj⟩).comap
      (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk).isoZero.hom)
    (divisorPre hres T j hj hb s hpr hmk)
    (hshape.isSmoothDivisor_boundary_comap T hV j hj
      (DivisorRedStep.seqPre hres blowupOfNoetherianIsNoetherian T j hj hb s hpr hmk))
    (isSmoothDivisor_divisorPre hres hshape T hV hO hD j hj hne hb hvl s hpr hmk)
    rfl
    (support_center_seqPre_zero_subset hres hshape T hV j hj hb s hpr hmk)
    (fun t _ => support_center_seqPre_subset hres hshape T j hj hb s hpr hmk t)
    (isOpen_preimage_support_center_seqPre_zero hres hshape T hV j hj hb s hpr hmk)
    (divisorPre_zero hres hshape T j hj hb s hpr hmk)
    (divisorPre_succ hres T j hj hb s hpr hmk)
    (coSupport_inter_divisorPre_eq_empty hres hfacts T hV hO hD j hj hne hb hvl s hpr hmk hfin)
    (exists_princCert_divisorPre hres hfacts hshape T hV hO hD j hj hne hb hvl s hpr hmk hcert)

theorem divisorFamily_kollarRules_shape
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hfacts : DivisorRedStepFacts hres blowupOfNoetherianIsNoetherian)
    (hshape : DivisorRedShapeFacts hres blowupOfNoetherianIsNoetherian)
    (n : ℕ) (L O : Principalization.{u})
    (hL : IsMaxOrderRedSpec (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.dim ≤ n → T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((kollarRules hres).divisorFamily L j T).obj t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((kollarRules hres).divisorFamily L j T).length,
              IsSmoothDivisor (((kollarRules hres).divisorFamily L j T).stageMap t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((kollarRules hres).divisorFamily L j T).isoZero.hom ∧
          (∀ t < ((kollarRules hres).divisorFamily L j T).length,
              ((((kollarRules hres).divisorFamily L j T).center t).support :
                  Set ↥(((kollarRules hres).divisorFamily L j T).obj t)) ⊆
                ((D t).support : Set ↥(((kollarRules hres).divisorFamily L j T).obj t))) ∧
          (b = true →
            0 < ((kollarRules hres).divisorFamily L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((kollarRules hres).divisorFamily L j T).center 0).support :
                Set ↥(((kollarRules hres).divisorFamily L j T).obj 0)))) ∧
            D 1 = (D 0).comap (((kollarRules hres).divisorFamily L j T).blowupMap 0)) ∧
          (∀ t < ((kollarRules hres).divisorFamily L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                strictTransform (((kollarRules hres).divisorFamily L j T).blowupMap t)
                  (((kollarRules hres).divisorFamily L j T).center t) (D t)) ∧
          (coSupport ((kollarRules hres).divisorFamily L j T).finalIdeal T.mult ∩
              ((D ((kollarRules hres).divisorFamily L j T).length).support :
                Set ↥(((kollarRules hres).divisorFamily L j T).obj
                  ((kollarRules hres).divisorFamily L j T).length)) = ∅) ∧
          (∀ t < ((kollarRules hres).divisorFamily L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              NonzeroOnComponents J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((kollarRules hres).divisorFamily L j T).otherBoundaryLocus j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((kollarRules hres).divisorFamily L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              PrincCert (D t).subscheme
                ((D t).subschemeι ≫ ((kollarRules hres).divisorFamily L j T).stageMap t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((kollarRules hres).divisorFamily L j T).otherBoundaryLocus j t)
                ((((kollarRules hres).divisorFamily L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have hNoe : AlgebraicGeometry.IsNoetherian T.scheme :=
    DivisorRedStep.isNoetherian_scheme_of_valid T hV
  show ShapeGoal T j hj ((kollarRules hres).divisorFamily L j T)
  rw [divisorFamily_kollarRules_eq_step hres L j T]
  by_cases hcs : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [DivisorRedStep.step_eq_empty_of_coSupport_empty hres blowupOfNoetherianIsNoetherian T
      (fun S _ => L S) j hj hcs]
    exact shapeGoal_of_coSupport_empty j hj
      (emptyMarkedSeq T.structMap T.ideal T.mult T.boundary)
      (emptyMarkedSeq_length T.structMap T.ideal T.mult T.boundary)
      (hshape.isSmoothDivisor_boundary_comap T hV j hj
        (emptyMarkedSeq T.structMap T.ideal T.mult T.boundary)) hcs
  · have hcoNE : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases DivisorRedStep.step_structure hres hfacts L j T hV hj hO hD hcs with
      ⟨htop, hpr, hmk0, heq⟩ | ⟨hne, hb, hpr, hmk0, heq⟩
    · have hvl : (DivisorRedStep.lowerTop T j hj).Valid :=
        hfacts.valid_lowerTop T hV hO hD j hj htop
      have hdimlow : (DivisorRedStep.lowerTop T j hj).dim < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcoNE j hj
          (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T)) hdim
      have hfin : coSupport ((L (DivisorRedStep.lowerTop T j hj)).ideal
          (L (DivisorRedStep.lowerTop T j hj)).length) T.mult = ∅ := by
        have hr := hL.resolves (DivisorRedStep.lowerTop T j hj) hvl hdimlow
        rw [MarkedBlowupSeq.resolves_iff, MarkedBlowupSeq.finalIdeal_eq] at hr
        exact hr
      rw [heq hmk0]
      exact shapeGoal_seqTop hres hfacts hshape T hV hO hD j hj htop hvl
        (L (DivisorRedStep.lowerTop T j hj)) hpr hmk0
        (fun t ht => hL.cert (DivisorRedStep.lowerTop T j hj) hvl hdimlow t ht) hfin
    · have hvl : (DivisorRedStep.lowerPre T j hj).Valid :=
        hfacts.valid_lowerPre T hV hO hD j hj hne
      have hdimlow : (DivisorRedStep.lowerPre T j hj).dim < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcoNE j hj
          (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj)) hdim
      have hfin : coSupport ((L (DivisorRedStep.lowerPre T j hj)).ideal
          (L (DivisorRedStep.lowerPre T j hj)).length) T.mult = ∅ := by
        have hr := hL.resolves (DivisorRedStep.lowerPre T j hj) hvl hdimlow
        rw [MarkedBlowupSeq.resolves_iff, MarkedBlowupSeq.finalIdeal_eq] at hr
        exact hr
      rw [heq hmk0]
      exact shapeGoal_seqPre hres hfacts hshape T hV hO hD j hj hne hb hvl
        (L (DivisorRedStep.lowerPre T j hj)) hpr hmk0
        (fun t ht => hL.cert (DivisorRedStep.lowerPre T j hj) hvl hdimlow t ht) hfin

end Hironaka

end
