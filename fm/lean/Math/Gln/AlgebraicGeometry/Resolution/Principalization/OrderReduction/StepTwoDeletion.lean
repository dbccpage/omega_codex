import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackSeqEquiv
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackComparisonData
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallStrictPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.PullbackDeletion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoTrimmed
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqDimBoundProof
import Gln.AlgebraicGeometry.Resolution.Statement

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace StepTwoDeletion

private theorem take_append_getElem_cons_drop {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem boundaryEquiv_congr_right {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : MarkedTriple.BoundaryEquiv L₁ L₂') :
    MarkedTriple.BoundaryEquiv L₁ L₂ := by
  subst h
  exact hbe

private theorem boundaryEquiv_congr_pair {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : MarkedTriple.BoundaryEquiv L₁' L₂') :
    MarkedTriple.BoundaryEquiv L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem isPullbackSeq_congr {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (sbase : BlowupSeq X₀)
    {t₁ t₂ : BlowupSeq Y₀} (h : t₁ = t₂) (hp : IsPullbackSeq φ t₁ sbase) :
    IsPullbackSeq φ t₂ sbase := by
  subst h
  exact hp

private theorem isPullbackSeq_congr_triple (F : Principalization.{u}) {X₀ : Scheme.{u}}
    (sbase : BlowupSeq X₀) {T₁ T₂ : MarkedTriple.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : IsPullbackSeq φ₁ (F T₁).toBlowupSeq sbase) :
    IsPullbackSeq φ₂ (F T₂).toBlowupSeq sbase := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem valid_of_eq {T₁ T₂ : MarkedTriple.{u}} (h : T₁ = T₂) (hv : T₂.Valid) :
    T₁.Valid := by
  subst h
  exact hv

private theorem dim_pred_of_eq {T₁ T₂ : MarkedTriple.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem orderBounded_of_eq {T₁ T₂ : MarkedTriple.{u}} (h : T₁ = T₂)
    (ho : T₂.OrderBounded) : T₁.OrderBounded := by
  subst h
  exact ho

private theorem locallyOfFiniteType_of_eq {T₁ T₂ : MarkedTriple.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.structMap) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.structMap := by
  subst h
  exact h₂

private theorem dBalanced_of_eq {T₁ T₂ : MarkedTriple.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.structMap)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.structMap)
    (hd : T₂.DBalanced h₂) : T₁.DBalanced h₁ := by
  subst h
  exact hd

private theorem isPullbackSeq_of_shift
    (P : ℕ → Prop) (A : ℕ → Principalization.{u}) (j c : ℕ)
    (hshift : IsDivisorShiftSpec P A)
    (W : MarkedTriple.{u}) (hWP : P W.dim) (hWO : W.OrderBounded)
    (hftW : AlgebraicGeometry.LocallyOfFiniteType W.structMap) (hWD : W.DBalanced hftW)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (Dv : W.scheme.IdealSheafData)
    (hBE₁ : MarkedTriple.BoundaryEquiv E₁ E₁')
    (hBE₂ : MarkedTriple.BoundaryEquiv E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.withBoundary (E₁ ++ Dv :: E₂)).Valid)
    (hV2 : (W.withBoundary (E₁' ++ Dv :: E₂')).Valid)
    {X₀ : Scheme.{u}} (φ : (W.withBoundary (E₁ ++ Dv :: E₂)).scheme ⟶ X₀)
    (sbase : BlowupSeq X₀)
    (hpull : IsPullbackSeq φ (A j (W.withBoundary (E₁ ++ Dv :: E₂))).toBlowupSeq sbase) :
    IsPullbackSeq φ (A c (W.withBoundary (E₁' ++ Dv :: E₂'))).toBlowupSeq sbase := by
  have hEq := hshift.shift W hWP hWO hftW hWD E₁ E₂ E₁' E₂' Dv hBE₁ hBE₂ hV1 hV2
  rw [hlen, hlen'] at hEq
  exact IsPullbackSeq.of_equiv hpull hEq

private theorem isPullbackSeq_of_pullbackAlong
    (P : ℕ → Prop) (A : ℕ → Principalization.{u}) (Bl : Principalization.{u}) (j c : ℕ)
    (hspec : IsDivisorRedSpec P j (A j) Bl) (hshift : IsDivisorShiftSpec P A)
    (V : MarkedTriple.{u}) (hVv : V.Valid) (hP : P V.dim) (hO : V.OrderBounded)
    (hftV : AlgebraicGeometry.LocallyOfFiniteType V.structMap) (hDb : V.DBalanced hftV)
    (Y : Scheme.{u}) (qy : Y ⟶ Spec (CommRingCat.of V.base)) (hmap : Y ⟶ V.scheme)
    (hsm : AlgebraicGeometry.Smooth hmap) (hqy : hmap ≫ V.structMap = qy)
    (LT : List Y.IdealSheafData)
    (hVv' : ((V.pullbackAlong Y qy hmap).withBoundary LT).Valid)
    (hP' : P ((V.pullbackAlong Y qy hmap).withBoundary LT).dim)
    (hO' : ((V.pullbackAlong Y qy hmap).withBoundary LT).OrderBounded)
    (hftV' : AlgebraicGeometry.LocallyOfFiniteType
      ((V.pullbackAlong Y qy hmap).withBoundary LT).structMap)
    (hDb' : ((V.pullbackAlong Y qy hmap).withBoundary LT).DBalanced hftV')
    (LV : List V.scheme.IdealSheafData) (hLV : V.boundary = LV)
    (hjLV : j < LV.length) (hcLT : c < LT.length)
    (hget : (LV[j]'hjLV).comap hmap = LT[c]'hcLT)
    (hfull : MarkedTriple.BoundaryEquiv (LV.map (fun D => D.comap hmap)) LT)
    (hpre : MarkedTriple.BoundaryEquiv ((LV.take j).map (fun D => D.comap hmap)) (LT.take c))
    (hsuf : MarkedTriple.BoundaryEquiv ((LV.drop (j + 1)).map (fun D => D.comap hmap))
      (LT.drop (c + 1))) :
    IsPullbackSeq hmap (A c ((V.pullbackAlong Y qy hmap).withBoundary LT)).toBlowupSeq
      (A j V).toBlowupSeq := by
  have := hsm
  have hPBb : (V.pullbackAlong Y qy hmap).boundary = LV.map (fun D => D.comap hmap) :=
    (MarkedTriple.pullbackAlong_boundary V Y qy hmap).trans
      (congrArg (List.map (fun D => D.comap hmap)) hLV)
  have hjV : j < V.boundary.length := by
    rw [hLV]
    exact hjLV
  have hmaplen : (LV.map (fun D => D.comap hmap)).length = LV.length := by simp
  have hlenPB : (V.pullbackAlong Y qy hmap).boundary.length = LV.length := by
    rw [hPBb]
    exact hmaplen
  have hjPB : j < (V.pullbackAlong Y qy hmap).boundary.length := by
    rw [hlenPB]
    exact hjLV
  have hPW : P (V.pullbackAlong Y qy hmap).dim := hP'
  have hOW : (V.pullbackAlong Y qy hmap).OrderBounded := hO'
  have hftW : AlgebraicGeometry.LocallyOfFiniteType (V.pullbackAlong Y qy hmap).structMap := hftV'
  have hDW : (V.pullbackAlong Y qy hmap).DBalanced hftW := hDb'
  have hLTbe : MarkedTriple.BoundaryEquiv LT (V.pullbackAlong Y qy hmap).boundary :=
    boundaryEquiv_congr_right LT (V.pullbackAlong Y qy hmap).boundary
      (LV.map (fun D => D.comap hmap)) hPBb hfull.symm
  have hPBV : (V.pullbackAlong Y qy hmap).Valid :=
    MarkedTriple.validBoundaryReplacement ((V.pullbackAlong Y qy hmap).withBoundary LT)
      (V.pullbackAlong Y qy hmap).boundary hVv' hLTbe
  have hsplitLV : (LV.take j).map (fun D => D.comap hmap) ++ (LT[c]'hcLT)
        :: (LV.drop (j + 1)).map (fun D => D.comap hmap) = LV.map (fun D => D.comap hmap) := by
    rw [← hget]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap hmap))
      (take_append_getElem_cons_drop LV j hjLV)
    simpa only [List.map_append, List.map_cons] using h
  have hsplitLT : LT.take c ++ (LT[c]'hcLT) :: LT.drop (c + 1) = LT :=
    take_append_getElem_cons_drop LT c hcLT
  have hPBself : (V.pullbackAlong Y qy hmap).withBoundary
        ((LV.take j).map (fun D => D.comap hmap) ++ (LT[c]'hcLT)
          :: (LV.drop (j + 1)).map (fun D => D.comap hmap)) = V.pullbackAlong Y qy hmap :=
    (congrArg (MarkedTriple.withBoundary (V.pullbackAlong Y qy hmap))
      (hsplitLV.trans hPBb.symm)).trans (MarkedTriple.withBoundary_self _)
  have hPBeq : (V.pullbackAlong Y qy hmap).withBoundary
        (LT.take c ++ (LT[c]'hcLT) :: LT.drop (c + 1))
      = (V.pullbackAlong Y qy hmap).withBoundary LT :=
    congrArg (MarkedTriple.withBoundary (V.pullbackAlong Y qy hmap)) hsplitLT
  have hpullPB := hspec.pullback_of_smooth V hVv hP hO hDb hjV Y qy hmap hqy hPBV hPW hOW hDW hjPB
  have hpull1 : IsPullbackSeq hmap
      (A j ((V.pullbackAlong Y qy hmap).withBoundary
        ((LV.take j).map (fun D => D.comap hmap) ++ (LT[c]'hcLT)
          :: (LV.drop (j + 1)).map (fun D => D.comap hmap)))).toBlowupSeq
      (A j V).toBlowupSeq :=
    isPullbackSeq_congr hmap (A j V).toBlowupSeq
      (eq_of_heq ((A j).toBlowupSeq_heq_of_eq hPBself.symm)) hpullPB
  have hV1 : ((V.pullbackAlong Y qy hmap).withBoundary
      ((LV.take j).map (fun D => D.comap hmap) ++ (LT[c]'hcLT)
        :: (LV.drop (j + 1)).map (fun D => D.comap hmap))).Valid := by
    rw [hPBself]
    exact hPBV
  have hV2 : ((V.pullbackAlong Y qy hmap).withBoundary
      (LT.take c ++ (LT[c]'hcLT) :: LT.drop (c + 1))).Valid := by
    rw [hPBeq]
    exact hVv'
  have hlenE1 : ((LV.take j).map (fun D => D.comap hmap)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have hlenE1' : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := isPullbackSeq_of_shift P A j c hshift (V.pullbackAlong Y qy hmap) hPW hOW hftW hDW
    ((LV.take j).map (fun D => D.comap hmap)) ((LV.drop (j + 1)).map (fun D => D.comap hmap))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'hcLT) hpre hsuf hlenE1 hlenE1' hV1 hV2 hmap
    (A j V).toBlowupSeq hpull1
  exact isPullbackSeq_congr hmap (A j V).toBlowupSeq
    (eq_of_heq ((A c).toBlowupSeq_heq_of_eq hPBeq)) hres

variable (P : ℕ → Prop) (A : ℕ → Principalization.{u}) (Bl : Principalization.{u}) (j : ℕ)
  (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
  (s' : MarkedBlowupData (StepTwoTrim.trimTriple S q).structMap (StepTwoTrim.trimTriple S q).ideal
      (StepTwoTrim.trimTriple S q).mult (StepTwoTrim.trimTriple S q).boundary)
  (Dt : PullbackComparison q s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
  (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
  (hftT : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (StepTwoTrim.trimTriple S q).structMap))

theorem isPullbackSeq_inner
    (hstar : StarFacts.{u})
    (hspec : IsDivisorRedSpec P j (A j) Bl)
    (hshift : IsDivisorShiftSpec P A)
    (hV : S.Valid) (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(StepTwoTrim.trimTriple S q).scheme,
      orderAt (StepTwoTrim.trimTriple S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hlive : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hPU : P (MaxContactStep.callTriple S s hftS [] 0).dim)
    (hVU : (MaxContactStep.callTriple S s hftS [] 0).Valid)
    (hPU' : P (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).dim)
    (hVU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).Valid) :
    IsPullbackSeq Dt.topMap
      (A (StepTwoTrim.survCount S q j)
        (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0)).toBlowupSeq
      (A j (MaxContactStep.callTriple S s hftS [] 0)).toBlowupSeq := by
  classical
  have hflatq : AlgebraicGeometry.Flat q := inferInstance
  have hsmoothTop : AlgebraicGeometry.Smooth Dt.topMap := Dt.smooth_topMap
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have hsmU := hVU.smooth
    rwa [CallStep.structMap_callTriple] at hsmU
  have hpb0 := StepTwoTrim.pullback_callTriple S q s s' Dt hstar hV hV' hftS hftT hsm [] 0 0
  have hOU := CallStep.orderBounded_callTriple hstar S hV hm hO s hftS [] 0 hVU
  have hDU := CallStep.dBalanced_callTriple hstar S hV hm hO s hftS [] 0 hVU
  have hOU' := CallStep.orderBounded_callTriple hstar (StepTwoTrim.trimTriple S q) hV' hm hO' s'
    hftT [] 0 hVU'
  have hDU' := CallStep.dBalanced_callTriple hstar (StepTwoTrim.trimTriple S q) hV' hm hO' s'
    hftT [] 0 hVU'
  have hUb : (MaxContactStep.callTriple S s hftS [] 0).boundary = s.boundary s.length := by
    simp
  have hjL : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (StepTwoTrim.le_length_topBoundary S s)
  have hcLT : StepTwoTrim.survCount S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (StepTwoTrim.survCount_lt S q j hj hlive)
      (StepTwoTrim.le_length_topBoundary (StepTwoTrim.trimTriple S q) s')
  have hget : ((s.boundary s.length)[j]'hjL).comap Dt.topMap
      = (s'.boundary s'.length)[StepTwoTrim.survCount S q j]'hcLT :=
    StepTwoTrim.topBoundary_comap_getElem S q s s' Dt hstar hV hV' j hj hlive
  have hfull : MarkedTriple.BoundaryEquiv
      ((s.boundary s.length).map (fun D => D.comap Dt.topMap)) (s'.boundary s'.length) :=
    ((StepTwoTrim.topMap_ideal_boundary S q s s' Dt hstar hV hV').2).symm
  have hpre : MarkedTriple.BoundaryEquiv
      (((s.boundary s.length).take j).map (fun D => D.comap Dt.topMap))
      ((s'.boundary s'.length).take (StepTwoTrim.survCount S q j)) :=
    StepTwoTrim.topBoundary_take_equiv S q s s' Dt hstar hV hV' j (le_of_lt hj)
  have hpre1 : MarkedTriple.BoundaryEquiv
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap Dt.topMap))
      ((s'.boundary s'.length).take (StepTwoTrim.survCount S q j + 1)) := by
    have hh := StepTwoTrim.topBoundary_take_equiv S q s s' Dt hstar hV hV' (j + 1) hj
    rwa [StepTwoTrim.survCount_succ_of_ne_top S q j hj hlive] at hh
  have hmapsplit : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap Dt.topMap)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap Dt.topMap)
      = (s.boundary s.length).map (fun D => D.comap Dt.topMap) := by
    rw [← List.map_append, List.take_append_drop]
  have hltsplit : (s'.boundary s'.length).take (StepTwoTrim.survCount S q j + 1)
        ++ (s'.boundary s'.length).drop (StepTwoTrim.survCount S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := boundaryEquiv_congr_pair _ _ _ _ hmapsplit hltsplit hfull
  have hsuf := StepTwoTrim.boundaryEquiv_cancel_left happ hpre1
  have hVW' := valid_of_eq hpb0 hVU'
  have hPW' := dim_pred_of_eq hpb0 P hPU'
  have hOW' := orderBounded_of_eq hpb0 hOU'
  have hftW' := locallyOfFiniteType_of_eq hpb0 hVU'.locallyOfFiniteType
  have hDW' := dBalanced_of_eq hpb0 hftW' hVU'.locallyOfFiniteType hDU'
  have hinner := isPullbackSeq_of_pullbackAlong P A Bl j (StepTwoTrim.survCount S q j) hspec hshift
    (MaxContactStep.callTriple S s hftS [] 0) hVU hPU hOU hVU.locallyOfFiniteType hDU
    (s'.obj s'.length) (Dt.topMap ≫ (MaxContactStep.callTriple S s hftS [] 0).structMap)
    Dt.topMap hsmoothTop rfl (s'.boundary s'.length)
    hVW' hPW' hOW' hftW' hDW'
    (s.boundary s.length) hUb hjL hcLT hget hfull hpre hsuf
  exact isPullbackSeq_congr_triple (A (StepTwoTrim.survCount S q j))
    (A j (MaxContactStep.callTriple S s hftS [] 0)).toBlowupSeq hpb0 Dt.topMap Dt.topMap
    HEq.rfl hinner

include Dt in
theorem isPullbackSeq_callStep
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hstar : StarFacts.{u})
    (hspec : IsDivisorRedSpec P j (A j) Bl)
    (hspec' : IsDivisorRedSpec P (StepTwoTrim.survCount S q j)
      (A (StepTwoTrim.survCount S q j)) Bl)
    (hshift : IsDivisorShiftSpec P A)
    (hV : S.Valid) (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(StepTwoTrim.trimTriple S q).scheme,
      orderAt (StepTwoTrim.trimTriple S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hlive : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hPU : P (MaxContactStep.callTriple S s hftS [] 0).dim)
    (hVU : (MaxContactStep.callTriple S s hftS [] 0).Valid)
    (hPU' : P (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).dim)
    (hVU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).Valid)
    (hdimU : (MaxContactStep.callTriple S s hftS [] 0).dim ≤ T.dim)
    (hdimU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).dim ≤ T.dim) :
    IsPullbackSeq q
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) (StepTwoTrim.trimTriple S q) s'
        [] 0 (StepTwoTrim.survCount S q j)).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).toMarkedSeq.toBlowupSeq := by
  classical
  have hjb : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (StepTwoTrim.le_length_topBoundary S s)
  have hjb' : StepTwoTrim.survCount S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (StepTwoTrim.survCount_lt S q j hj hlive)
      (StepTwoTrim.le_length_topBoundary (StepTwoTrim.trimTriple S q) s')
  obtain ⟨hmk, hEq, -⟩ := CallStep.callStep_eq_concat hstar hinv T P A Bl j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 hftS hdimU hPU hVU hjb (by simp)
  obtain ⟨hmk', hEq', -⟩ := CallStep.callStep_eq_concat hstar hinv T P A Bl
    (StepTwoTrim.survCount S q j) hspec' (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (StepTwoTrim.trimTriple S q) hV' hm hO' s' [] 0 hftT hdimU' hPU' hVU' hjb' (by simp)
  rw [hEq, hEq']
  refine isPullbackSeq_concat_marked q s _ s' _ hinv Dt ?_
  exact PullbackComparison.toData
    (IsPullbackSeq.nonemptyPullbackComparison
      (isPullbackSeq_inner (P := P) (A := A) (Bl := Bl) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (Dt := Dt) (hftS := hftS) (hftT := hftT) (hstar := hstar)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (hO' := hO') (hj := hj) (hlive := hlive) (hPU := hPU) (hVU := hVU) (hPU' := hPU')
        (hVU' := hVU'))).some

include Dt in
def callStepComparison
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hstar : StarFacts.{u})
    (hspec : IsDivisorRedSpec P j (A j) Bl)
    (hspec' : IsDivisorRedSpec P (StepTwoTrim.survCount S q j)
      (A (StepTwoTrim.survCount S q j)) Bl)
    (hshift : IsDivisorShiftSpec P A)
    (hV : S.Valid) (hV' : (StepTwoTrim.trimTriple S q).Valid)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(StepTwoTrim.trimTriple S q).scheme,
      orderAt (StepTwoTrim.trimTriple S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hlive : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hPU : P (MaxContactStep.callTriple S s hftS [] 0).dim)
    (hVU : (MaxContactStep.callTriple S s hftS [] 0).Valid)
    (hPU' : P (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).dim)
    (hVU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).Valid)
    (hdimU : (MaxContactStep.callTriple S s hftS [] 0).dim ≤ T.dim)
    (hdimU' : (MaxContactStep.callTriple (StepTwoTrim.trimTriple S q) s' hftT [] 0).dim ≤ T.dim) :
    PullbackComparison q
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) (StepTwoTrim.trimTriple S q) s'
        [] 0 (StepTwoTrim.survCount S q j)).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).toMarkedSeq.toBlowupSeq :=
  (IsPullbackSeq.nonemptyPullbackComparison
    (isPullbackSeq_callStep (P := P) (A := A) (Bl := Bl) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (Dt := Dt) (hftS := hftS) (hftT := hftT)
      (hinv := hinv) (T := T) (hstar := hstar) (hspec := hspec) (hspec' := hspec')
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hO' := hO')
      (hj := hj) (hlive := hlive) (hPU := hPU) (hVU := hVU) (hPU' := hPU') (hVU' := hVU')
      (hdimU := hdimU) (hdimU' := hdimU'))).some

end StepTwoDeletion

end Hironaka

end
