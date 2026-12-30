import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentEffective
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimFinite
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallStrictPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.ChartMapProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoverContactCharts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

def EtaleAdmissibleStability : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    IsAdmissibleHypersurface k p A μ H →
      IsAdmissibleHypersurface k (q ≫ p) (A.comap q) μ (H.comap q)

namespace StarDescent

private theorem prop_pullback_fst {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem prop_pullback_snd {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem prop_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem map_comap_eq_of_comp_eq {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem heq_stepTwo_toBlowupSeq_of_eq (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → ℕ → S.Seq)
    {S₁ S₂ : MarkedTriple.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (MaxContactBody.stepTwo hinv T rc S₁ H₁).toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T rc S₂ H₂).toMarkedSeq.toBlowupSeq := by
  subst hS
  have hEq : H₁ = H₂ := eq_of_heq hH
  subst hEq
  rfl

private theorem orderReduction_lemma9 (hin : OrderRed.CorrectnessInputs.{u})
    (S' : MarkedTriple.{u})
    (hV : S'.Valid) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.structMap)) :
    CoordinatesDef2 (f ≫ S'.structMap)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := hin.valid_pullbackAlong S' hV Y (f ≫ S'.structMap) f rfl
  have hs : (S'.pullbackAlong Y (f ≫ S'.structMap) f).structMap = f ≫ S'.structMap :=
    MarkedTriple.pullbackAlong_structMap S' Y (f ≫ S'.structMap) f
  have hb : (S'.pullbackAlong Y (f ≫ S'.structMap) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    MarkedTriple.pullbackAlong_boundary S' Y (f ≫ S'.structMap) f
  have hsnc := hpb.snc
  rw [hs, hb] at hsnc
  exact hsnc

private theorem isStrictPullbackSeq_stepTwo_pbTriple (hstar : StarFacts.{u})
    (hin : OrderRed.CorrectnessInputs.{u})
    (hmc : StepTwoBaseChange₂.TunedMaxContactInvariant.{u}) (hsap : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (hPT : P T.dim)
    (S : MarkedTriple.{u}) (hSV : S.Valid)
    (hSO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hSdim : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (hqSm : AlgebraicGeometry.Smooth q) (hqFl : AlgebraicGeometry.Flat q)
    (hqSu : AlgebraicGeometry.Surjective q) (hqEt : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.structMap)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.structMap)]
    (H' : X'.IdealSheafData)
    (hadm' : IsAdmissibleHypersurface S.base (q ≫ S.structMap) (S.ideal.comap q) S.mult H')
    (hsnc' : CoordinatesDef2 (q ≫ S.structMap) [H']) :
    IsStrictPullbackSeq q
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S')
        (CallStep.pbTriple S q) H').toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq := by
  have := hqSm
  have := hqFl
  have := hqSu
  have := hqEt
  have hNS : AlgebraicGeometry.IsNoetherian S.scheme := hSV.isNoetherian
  have hLNS : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (CallStep.pbTriple S q).Valid :=
    hin.valid_pullbackAlong S hSV X' (q ≫ S.structMap) q rfl
  have hdim' : (CallStep.pbTriple S q).dim ≤ T.dim :=
    le_trans (hin.schemeDim_le_of_etale X' S.scheme q hSV.topologicalKrullDim_lt_top) hSdim
  refine StepTwoBaseChange₂.isStrictPullbackSeq_stepTwo hstar hin hmc hsap hinv P hmono A B hspec T hPT
    S hSV hSO hSdim H hH hHsnc q hV' hdim' H' ?_ ?_
  · intro _inst
    exact hadm'
  · exact hsnc'

private theorem exists_blowupData_isStrictPullbackSeq_stepTwo (hstar : StarFacts.{u})
    (hin : OrderRed.CorrectnessInputs.{u})
    (hmc : StepTwoBaseChange₂.TunedMaxContactInvariant.{u}) (hsap : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (hPT : P T.dim)
    (S : MarkedTriple.{u}) (hSV : S.Valid)
    (hSO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hSdim : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (hgEt : AlgebraicGeometry.Etale g) (hgSm : AlgebraicGeometry.Smooth g)
    (hgFl : AlgebraicGeometry.Flat g) (hgSu : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.structMap = g ≫ φ)
    (Itop : T.scheme.IdealSheafData) (hgi : S.ideal = Itop.comap g)
    (Etop : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) Etop)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H]) :
    ∃ d : BlowupData T.scheme,
      IsStrictPullbackSeq g
        (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq
        d.toSeq := by
  classical
  have := hSV.charZero
  have := hSV.smooth
  have := hSV.locallyOfFiniteType
  have := hSV.quasiCompact
  have := hgEt
  have := hgSm
  have := hgFl
  have := hgSu
  have hNS : AlgebraicGeometry.IsNoetherian S.scheme := hSV.isNoetherian
  have hNSp : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have hQCg : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hcolS : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.structMap = b ≫ S.structMap := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have hcolI : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : Itop.comap (a ≫ g) = Itop.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have hcolB : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact map_comap_eq_of_comp_eq a b g hab Etop
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      CallStep.pbTriple S a = CallStep.pbTriple S b := by
    intro W a b hab
    simp only [CallStep.pbTriple, MarkedTriple.pullbackAlong]
    rw [hcolS W a b hab, hcolI W a b hab, hcolB W a b hab]
  have hEt1 : AlgebraicGeometry.Etale (pullback.fst g g) :=
    prop_pullback_fst g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hEt2 : AlgebraicGeometry.Etale (pullback.snd g g) :=
    prop_pullback_snd g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSm1 : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    prop_pullback_fst g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSm2 : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    prop_pullback_snd g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSu1 : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    prop_pullback_fst g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hSu2 : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    prop_pullback_snd g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hFl1 : AlgebraicGeometry.Flat (pullback.fst g g) :=
    prop_pullback_fst g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hFl2 : AlgebraicGeometry.Flat (pullback.snd g g) :=
    prop_pullback_snd g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have hQ1 : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    prop_pullback_fst g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have hQ2 : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    prop_pullback_snd g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have hSm1' : AlgebraicGeometry.Smooth (pullback.fst g g) := hSm1
  have hSm2' : AlgebraicGeometry.Smooth (pullback.snd g g) := hSm2
  have hQC1 : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.structMap) :=
    prop_comp (pullback.fst g g) S.structMap
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hQC2 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.structMap) :=
    prop_comp (pullback.snd g g) S.structMap
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hLF1 : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.structMap) :=
    prop_comp (pullback.fst g g) S.structMap
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hLF2 : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.structMap) :=
    prop_comp (pullback.snd g g) S.structMap
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have hcond : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have hstruct : pullback.snd g g ≫ S.structMap = pullback.fst g g ≫ S.structMap :=
    hcolS (pullback g g) (pullback.snd g g) (pullback.fst g g) hcond
  have hideal : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    hcolI (pullback g g) (pullback.snd g g) (pullback.fst g g) hcond
  have htriple : CallStep.pbTriple S (pullback.snd g g)
      = CallStep.pbTriple S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) hcond
  have hadm1 : IsAdmissibleHypersurface S.base (pullback.fst g g ≫ S.structMap)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    hsap S.base S.scheme S.structMap (pullback g g) (pullback.fst g g) S.ideal S.mult
      hSV.one_le_mult H hH
  have hadm2 : IsAdmissibleHypersurface S.base (pullback.snd g g ≫ S.structMap)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    isAdmissibleHypersurface_of_eq S.base hstruct.symm hideal.symm rfl hadm1
  have hVb : (S.withBoundary [H]).Valid :=
    { charZero := hSV.charZero
      locallyOfFiniteType := hSV.locallyOfFiniteType
      nonzeroOnComponents := hSV.nonzeroOnComponents
      one_le_mult := hSV.one_le_mult
      quasiCompact := hSV.quasiCompact
      smooth := hSV.smooth
      snc := hHsnc }
  have hsnc1 : CoordinatesDef2 (pullback.fst g g ≫ S.structMap) [H.comap (pullback.fst g g)] :=
    orderReduction_lemma9 hin (S.withBoundary [H]) hVb (pullback.fst g g) hSm1 hQC1
  have hsnc2 : CoordinatesDef2 (pullback.snd g g ≫ S.structMap) [H.comap (pullback.fst g g)] := by
    rw [hstruct]
    exact hsnc1
  have hs1 := isStrictPullbackSeq_stepTwo_pbTriple hstar hin hmc hsap hinv P hmono A B hspec T hPT
    S hSV hSO hSdim H hH hHsnc (pullback.fst g g) hSm1 hFl1 hSu1 hEt1
    (H.comap (pullback.fst g g)) hadm1 hsnc1
  have hs2 := isStrictPullbackSeq_stepTwo_pbTriple hstar hin hmc hsap hinv P hmono A B hspec T hPT
    S hSV hSO hSdim H hH hHsnc (pullback.snd g g) hSm2 hFl2 hSu2 hEt2
    (H.comap (pullback.fst g g)) hadm2 hsnc2
  have hseq : (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S')
        (CallStep.pbTriple S (pullback.snd g g))
        (H.comap (pullback.fst g g))).toMarkedSeq.toBlowupSeq
      = (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S')
        (CallStep.pbTriple S (pullback.fst g g))
        (H.comap (pullback.fst g g))).toMarkedSeq.toBlowupSeq :=
    eq_of_heq (heq_stepTwo_toBlowupSeq_of_eq hinv T (fun S' _ i => A i S') htriple
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have hs2' : IsStrictPullbackSeq (pullback.snd g g)
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S')
        (CallStep.pbTriple S (pullback.fst g g))
        (H.comap (pullback.fst g g))).toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq := by
    rw [← hseq]
    exact hs2
  have hbc1 : IsStrictPullbackSeq (pullback.fst g g)
      ((MaxContactBody.stepTwo hinv T (fun S' _ i => A i S')
          S H).toMarkedSeq.toBlowupSeq.baseChangeSeq (pullback.fst g g))
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq :=
    isStrictPullbackSeq_baseChangeSeq _ _
  have hbc2 : IsStrictPullbackSeq (pullback.snd g g)
      ((MaxContactBody.stepTwo hinv T (fun S' _ i => A i S')
          S H).toMarkedSeq.toBlowupSeq.baseChangeSeq (pullback.snd g g))
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq :=
    isStrictPullbackSeq_baseChangeSeq _ _
  have e1 := hbc1.unique hs1
  have e2 := hbc2.unique hs2'
  obtain ⟨s, hs⟩ := exists_blowupSeq_isStrictPullbackSeq_of_equiv_baseChangeSeq g
    (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq
    (e1.trans e2.symm)
  exact ⟨BlowupData.ofSeq s, hs.equiv_lower (BlowupData.ofSeq_toSeq_equiv s).symm⟩

theorem exists_blowupData_isStrictPullbackSeq_coverSeq
    (hstar : StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (hmc : StepTwoBaseChange₂.TunedMaxContactInvariant.{u})
    (hsap : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) :
    ∃ d : BlowupData T.scheme,
      IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).toSeq
        d.toSeq := by
  classical
  obtain ⟨d, hd⟩ :=
    exists_blowupData_isStrictPullbackSeq_stepTwo hstar hin hmc hsap hinv P hmono A B hspec
      T h.dim_prop
      (MaxContactStep.coverTriple T h.valid) (MaxContactStepTwo.valid_coverTriple hstar P T h)
      (MaxContactStepTwo.orderAt_coverTriple_ideal_le hstar P T h)
      (hstar.coverTriple_dim_le T h.valid)
      (MaxContactStep.coverMap T h.valid)
      (MaxContactStep.etale_coverMap_of_valid T h.valid)
      (MaxContactStep.smooth_coverMap_of_valid T h.valid)
      (MaxContactStep.flat_coverMap_of_valid T h.valid)
      (MaxContactStep.surjective_coverMap T h.valid (hstar.exists_goodCover T h.valid h.orderLE))
      T.structMap rfl
      (MaxContactStep.tunedIdeal T h.valid) rfl
      T.boundary rfl
      (MaxContactStep.coverContact T h.valid)
      (by
        intro _inst
        exact MaxContactStepTwo.isAdmissibleHypersurface_coverContact hstar P T h)
      (MaxContactStepTwo.orderReduction_lemma11 hstar P T h)
  have hcs : MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)
      = MaxContactBody.stepTwo hinv T (fun S' _ i => A i S')
          (MaxContactStep.coverTriple T h.valid)
          (MaxContactStep.coverContact T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← MarkedBlowupData.toMarkedSeq_toBlowupSeq]
  exact hd

end StarDescent

end Hironaka

end
