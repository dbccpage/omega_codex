import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallStrictPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace Hironaka

private theorem prod_map_comap {X Y : Scheme.{u}} (q : X ⟶ Y) (Ls : List Y.IdealSheafData) :
    (Ls.map (fun A => A.comap q)).prod = Ls.prod.comap q := by
  induction Ls with
  | nil => simp
  | cons a L ih => simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_mul_res, ih]

private theorem map_comap_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (l : List Z.IdealSheafData) :
    (l.map (fun A => A.comap h)).map (fun A => A.comap g) = l.map (fun A => A.comap (g ≫ h)) := by
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp

private theorem isPullback_structMap_of_index_eq {X Y Z : Scheme.{u}} (b : BlowupSeq X) {i j : ℕ}
    (h : i = j) {σ : Z ⟶ b.obj i} {v : Z ⟶ Y} {g : Y ⟶ X}
    (hp : IsPullback σ v (b.structMap i) g) :
    IsPullback (σ ≫ eqToHom (congrArg (fun n => b.obj n) h)) v (b.structMap j) g := by
  subst h
  simpa using hp

private theorem append_drop_eq_map_comap {X Y : Scheme.{u}} (g : Y ⟶ X)
    (Es Bs : List X.IdealSheafData) (Et Bt : List Y.IdealSheafData) (keep : ℕ)
    (hE : Et = Es.map (fun A => A.comap g)) (hB : Bt = Bs.map (fun A => A.comap g)) :
    Et ++ Bt.drop keep = (Es ++ Bs.drop keep).map (fun A => A.comap g) := by
  subst hE
  subst hB
  rw [List.map_append, List.map_drop]

private theorem markedTriple_mk_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData} (hI : I = I') (hm : m = m') (hE : E = E') :
    MarkedTriple.mk k X q I m E = MarkedTriple.mk k X q I' m' E' := by
  subst hI
  subst hm
  subst hE
  rfl

private theorem isStrictPullbackSeq_of_morphism_eq {X' X : Scheme.{u}} {g g' : X' ⟶ X} (h : g = g')
    {t : BlowupSeq X'} {s : BlowupSeq X} (hd : IsStrictPullbackSeq g t s) :
    IsStrictPullbackSeq g' t s := by
  subst h
  exact hd

private theorem valid_of_markedTriple_eq {T T' : MarkedTriple.{u}} (h : T = T') (hv : T'.Valid) :
    T.Valid := by
  subst h
  exact hv

private theorem prop_dim_of_markedTriple_eq (P : ℕ → Prop) {T T' : MarkedTriple.{u}} (h : T = T')
    (hp : P T'.dim) : P T.dim := by
  subst h
  exact hp

private theorem orderBounded_of_markedTriple_eq {T T' : MarkedTriple.{u}} (h : T = T')
    (ho : T'.OrderBounded) : T.OrderBounded := by
  subst h
  exact ho

private theorem boundary_length_lt_of_markedTriple_eq {T T' : MarkedTriple.{u}} (h : T = T') {j : ℕ}
    (hj : j < T'.boundary.length) : j < T.boundary.length := by
  subst h
  exact hj

private theorem dBalanced_of_markedTriple_eq {T T' : MarkedTriple.{u}} (h : T = T')
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap)
    (hft' : AlgebraicGeometry.LocallyOfFiniteType T'.structMap)
    (hd : T'.DBalanced hft') : T.DBalanced hft := by
  subst h
  exact hd

private theorem isStrictPullbackSeq_of_markedTriple_eq (A : Principalization.{u})
    {T T' : MarkedTriple.{u}} (h : T = T')
    {X : Scheme.{u}} {B : BlowupSeq X} {φ : T.scheme ⟶ X} {φ' : T'.scheme ⟶ X} (hφ : HEq φ φ')
    (hd : IsStrictPullbackSeq φ (A T).toBlowupSeq B) :
    IsStrictPullbackSeq φ' (A T').toBlowupSeq B := by
  subst h
  cases hφ
  exact hd

private def strictPullbackSeqOfEq {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSeq X'} {s s' : BlowupSeq X} (ht : t = t') (hs : s = s')
    (D : StrictPullbackSeq g t s) : StrictPullbackSeq g t' s' := by
  subst ht
  subst hs
  exact D

private theorem isStrictPullbackSeq_of_markedBlowupData_eq {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    {a b : MarkedBlowupData p I m E} {a' b' : MarkedBlowupData p' I' m' E'}
    (ha : a = b) (ha' : a' = b')
    (H : IsStrictPullbackSeq g a'.toMarkedSeq.toBlowupSeq a.toMarkedSeq.toBlowupSeq) :
    IsStrictPullbackSeq g b'.toMarkedSeq.toBlowupSeq b.toMarkedSeq.toBlowupSeq := by
  subst ha
  subst ha'
  exact H

def IsDerivBaseChange : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X Y : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth pX] [AlgebraicGeometry.LocallyOfFiniteType pX]
    [AlgebraicGeometry.Smooth pY] [AlgebraicGeometry.LocallyOfFiniteType pY]
    (q : Y ⟶ X),
    IsPullback q pY pX (specMapField k L f) →
      ∀ (r : ℕ) (I : X.IdealSheafData),
        derivIdealSheafIter L pY r (I.comap q) = (derivIdealSheafIter k pX r I).comap q

theorem tuned_comap_of_isPullback (hderiv : IsDerivBaseChange.{u})
    (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    {X Y : Scheme.{u}} (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth pX] [AlgebraicGeometry.LocallyOfFiniteType pX]
    [AlgebraicGeometry.Smooth pY] [AlgebraicGeometry.LocallyOfFiniteType pY]
    (q : Y ⟶ X) (hq : IsPullback q pY pX (specMapField k L f))
    (I : X.IdealSheafData) (m : ℕ) :
    tuned L pY (I.comap q) m = (tuned k pX I m).comap q := by
  rw [tuned_eq, tuned_eq, tunedSheaf_eq, tunedSheaf_eq, Scheme.IdealSheafData.comap_iSup]
  refine iSup_congr fun c => ?_
  rw [← prod_map_comap q, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  simp [Function.comp_apply, hderiv k L f X Y pX pY q hq r I,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]

namespace MarkedBlowupData

theorem isStrictPullbackSeq_concat_field {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (s : MarkedBlowupData p I m E)
    (u : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (s' : MarkedBlowupData p' I' m' E')
    (u' : MarkedBlowupData (s'.proj s'.length ≫ p') (s'.ideal s'.length) m'
      (s'.boundary s'.length))
    (hinv : IsoInvariance.{u})
    (D : StrictPullbackSeq g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (D' : StrictPullbackSeq D.topMap u'.toMarkedSeq.toBlowupSeq u.toMarkedSeq.toBlowupSeq) :
    IsStrictPullbackSeq g ((s'.concat u' hinv).toMarkedSeq.toBlowupSeq)
      ((s.concat u hinv).toMarkedSeq.toBlowupSeq) :=
  Hironaka.isStrictPullbackSeq_concat (g := g) s.toBlowupData u.toBlowupData s'.toBlowupData
    u'.toBlowupData D D'

end MarkedBlowupData

namespace CallStep

variable (S : MarkedTriple.{u}) (L : Type u) [Field L] (f : S.base →+* L)
  (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
  (t : MarkedBlowupData (S.baseChange L f).structMap (S.baseChange L f).ideal
      (S.baseChange L f).mult (S.baseChange L f).boundary)

theorem bcLength_eq
    (D : StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq) :
    t.length = s.length := by
  have h : t.toMarkedSeq.length = s.toMarkedSeq.length := D.length_eq
  rw [MarkedBlowupData.toMarkedSeq_length, MarkedBlowupData.toMarkedSeq_length] at h
  exact h

noncomputable def bcTopMap
    (D : StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq) :
    t.obj t.length ⟶ s.obj s.length :=
  D.topMap

theorem bcTopMap_eq
    (D : StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq) :
    bcTopMap S L f s t D = D.topMap := rfl

@[reducible] noncomputable def bcExtra
    (D : StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (Ls : List (s.obj s.length).IdealSheafData) : List (t.obj t.length).IdealSheafData :=
  Ls.map (fun A => A.comap (bcTopMap S L f s t D))

theorem isStrictPullbackSeq_callStep_baseChange
    (D : StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    [CharZero L]
    [AlgebraicGeometry.Flat (pullback.fst S.structMap (specMapField S.base L f))]
    (hderiv : IsDerivBaseChange.{u}) (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (A : ℕ → Principalization.{u}) (Bp : Principalization.{u}) (j : ℕ)
    (hspec : IsDivisorRedSpec P j (A j) Bp)
    (T T' : MarkedTriple.{u})
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.baseChange L f).structMap))
    (hV : S.Valid) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hNs : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (S.baseChange L f).Valid)
    (hO' : ∀ x : ↥(S.baseChange L f).scheme,
      orderAt (S.baseChange L f).ideal x ≤ ((S.baseChange L f).mult : ℕ∞))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (MaxContactStep.callTriple S s hftS extra keep).dim ≤ T.dim)
    (hP : P (MaxContactStep.callTriple S s hftS extra keep).dim)
    (hVc : (MaxContactStep.callTriple S s hftS extra keep).Valid)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ Dv ∈ (s.boundary s.length).take keep,
      coSupport (s.ideal s.length) S.mult ∩ (Dv.support : Set ↥(s.obj s.length)) = ∅)
    (hdim' : (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep).dim ≤ T'.dim)
    (hP' : P (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep).dim)
    (hVc' : (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep).Valid)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (bcExtra S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep' : ∀ Dv ∈ (t.boundary t.length).take keep,
      coSupport (t.ideal t.length) (S.baseChange L f).mult ∩
        (Dv.support : Set ↥(t.obj t.length)) = ∅)
    (hVb : ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).Valid)
    (hPb : P ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).dim)
    (hOb : ∀ x : ↥((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).scheme,
      orderAt ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).ideal x ≤
        ((MaxContactStep.callTriple S s hftS extra keep).mult : ℕ∞))
    (hDb : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).structMap,
      ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).DBalanced hft) :
    Nonempty (StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      (MaxContactBody.callStep hinv T' (fun S' _ i => A i S') (S.baseChange L f) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap)
        keep j).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S' _ i => A i S') S s extra keep
        j).toMarkedSeq.toBlowupSeq) := by
  classical
  have hlen : t.length = s.length := bcLength_eq S L f s t D
  have hm' : 1 ≤ (S.baseChange L f).mult := hm
  have hbe : bcExtra S L f s t D extra = extra.map (fun A => A.comap D.topMap) := rfl
  obtain ⟨hmk1, heq1, -⟩ :=
    CallStep.callStep_eq_concat hstar hinv T P A Bp j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) S hV hm hO s extra keep hftS hdim hP hVc hj hsep
  obtain ⟨hmk2, heq2, -⟩ :=
    CallStep.callStep_eq_concat hstar hinv T' P A Bp j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) (S.baseChange L f) hV' hm' hO' t (bcExtra S L f s t D extra) keep
      hftT hdim' hP' hVc' hj' hsep'
  have hcz : CharZero S.base := hV.charZero
  have hsmA : AlgebraicGeometry.Smooth
      ((s.proj s.length ≫ S.structMap : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hVc.smooth
  have hsmB : AlgebraicGeometry.Smooth
      ((t.proj t.length ≫ (S.baseChange L f).structMap :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    hVc'.smooth
  have hftA : AlgebraicGeometry.LocallyOfFiniteType
      ((s.proj s.length ≫ S.structMap : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hftS
  have hftB : AlgebraicGeometry.LocallyOfFiniteType
      ((t.proj t.length ≫ (S.baseChange L f).structMap :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    hftT
  have hbase : IsPullback (D.comp t.length le_rfl)
      (t.toMarkedSeq.toBlowupSeq.structMap t.length)
      (s.toMarkedSeq.toBlowupSeq.structMap t.length)
      (pullback.fst S.structMap (specMapField S.base L f)) :=
    isPullback_structMap_of_isPullback_blowupMap
      (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq t.length D.comp D.comp_zero D.pullback
      t.length le_rfl
  have hbase2 := isPullback_structMap_of_index_eq s.toMarkedSeq.toBlowupSeq hlen hbase
  have hbase3 := hbase2.paste_vert
    (IsPullback.of_hasPullback S.structMap (specMapField S.base L f))
  have e1 : t.toMarkedSeq.toBlowupSeq.structMap t.length = t.proj t.length :=
    MarkedBlowupData.toMarkedSeq_structMap t t.length
  have e2 : s.toMarkedSeq.toBlowupSeq.structMap s.length = s.proj s.length :=
    MarkedBlowupData.toMarkedSeq_structMap s s.length
  have hsq : IsPullback D.topMap (t.proj t.length ≫ (S.baseChange L f).structMap)
      (s.proj s.length ≫ S.structMap) (specMapField S.base L f) := by
    rw [← e1, ← e2]
    exact hbase3
  have hsq1 : IsPullback D.topMap (t.proj t.length ≫ (S.baseChange L f).structMap)
      (MaxContactStep.callTriple S s hftS extra keep).structMap
      (specMapField (MaxContactStep.callTriple S s hftS extra keep).base L f) := hsq
  obtain ⟨ι, hfst, hsnd⟩ :
      ∃ e : t.obj t.length ≅ pullback (MaxContactStep.callTriple S s hftS extra keep).structMap
          (specMapField (MaxContactStep.callTriple S s hftS extra keep).base L f),
        (e.hom ≫ pullback.fst (MaxContactStep.callTriple S s hftS extra keep).structMap
            (specMapField (MaxContactStep.callTriple S s hftS extra keep).base L f) = D.topMap) ∧
          (e.hom ≫ pullback.snd (MaxContactStep.callTriple S s hftS extra keep).structMap
              (specMapField (MaxContactStep.callTriple S s hftS extra keep).base L f)
            = t.proj t.length ≫ (S.baseChange L f).structMap) :=
    ⟨hsq1.isoPullback, hsq1.isoPullback_hom_fst, hsq1.isoPullback_hom_snd⟩
  have hisoι : IsIso ι.hom := inferInstance
  have hsmι : AlgebraicGeometry.Smooth ι.hom := inferInstance
  have hsurjι : AlgebraicGeometry.Surjective ι.hom := inferInstance
  have hdiv := (MarkedBlowupData.isMarked_self s).divisible
  have hpi := MarkedBlowupData.pbMap_ideal (d := s.toBlowupData) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.structMap (specMapField S.base L f)) t D hdiv
    t.length le_rfl
  have hpb := MarkedBlowupData.pbMap_boundary (d := s.toBlowupData) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.structMap (specMapField S.base L f)) t D hNs hNt
    t.length le_rfl
  have hpm : MarkedBlowupData.pbMap (q := (S.baseChange L f).structMap)
      (g := pullback.fst S.structMap (specMapField S.base L f)) (I := S.ideal) (m := S.mult)
      (E := S.boundary) (d := s.toBlowupData) t D t.length le_rfl ≫
        eqToHom (congrArg (fun n => s.obj n) hlen) = D.topMap := rfl
  have htop_ideal : t.ideal t.length = (s.ideal s.length).comap D.topMap := by
    refine hpi.trans ?_
    rw [MarkedBlowupData.ctrlIdeal_eq_ideal s t.length (le_of_eq hlen),
      MarkedBlowupData.ideal_congr_index s hlen, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => (s.ideal s.length).comap q) hpm
  have htop_bdry : t.boundary t.length
      = (s.boundary s.length).map (fun A => A.comap D.topMap) := by
    refine hpb.trans ?_
    rw [MarkedBlowupData.bdry_eq_boundary s t.length (le_of_eq hlen),
      MarkedBlowupData.boundary_congr_index s hlen, List.map_map]
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_apply, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => A.comap q) hpm
  have htuned := tuned_comap_of_isPullback hderiv S.base L f
    (s.proj s.length ≫ S.structMap) (t.proj t.length ≫ (S.baseChange L f).structMap)
    D.topMap hsq (s.ideal s.length) S.mult
  have hid : (MaxContactStep.callTriple (S.baseChange L f) t hftT
        (bcExtra S L f s t D extra) keep).ideal
      = ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).ideal.comap ι.hom := by
    have hA : ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).ideal.comap ι.hom
        = (CallStep.tunedTop S s hftS).comap D.topMap := by
      refine Eq.trans (congrArg (fun I => I.comap ι.hom)
        (MarkedTriple.baseChange_ideal (MaxContactStep.callTriple S s hftS extra keep) L f)) ?_
      refine Eq.trans (Scheme.IdealSheafData.comap_comp _ _ _).symm ?_
      refine Eq.trans (congrArg
        (fun m => (MaxContactStep.callTriple S s hftS extra keep).ideal.comap m) hfst) ?_
      exact congrArg (fun I => I.comap D.topMap)
        (CallStep.ideal_callTriple S s hftS extra keep)
    have hB : (MaxContactStep.callTriple (S.baseChange L f) t hftT
          (bcExtra S L f s t D extra) keep).ideal
        = (CallStep.tunedTop S s hftS).comap D.topMap := by
      rw [CallStep.ideal_callTriple (S.baseChange L f) t hftT (bcExtra S L f s t D extra) keep,
        CallStep.tunedTop_eq (S.baseChange L f) t hftT, CallStep.tunedTop_eq S s hftS,
        htop_ideal]
      exact htuned
    exact hB.trans hA.symm
  have hbd : (MaxContactStep.callTriple (S.baseChange L f) t hftT
        (bcExtra S L f s t D extra) keep).boundary
      = (((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).boundary).map
          (fun Dv => Dv.comap ι.hom) := by
    have r1 : (((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).boundary).map
          (fun Dv => Dv.comap ι.hom)
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.topMap) := by
      refine Eq.trans (congrArg (fun l => l.map (fun Dv => Dv.comap ι.hom))
        (MarkedTriple.baseChange_boundary
          (MaxContactStep.callTriple S s hftS extra keep) L f)) ?_
      refine Eq.trans (map_comap_comp ι.hom
        (pullback.fst (MaxContactStep.callTriple S s hftS extra keep).structMap
          (specMapField (MaxContactStep.callTriple S s hftS extra keep).base L f))
        (MaxContactStep.callTriple S s hftS extra keep).boundary) ?_
      refine Eq.trans (congrArg (fun m =>
        (MaxContactStep.callTriple S s hftS extra keep).boundary.map
          (fun A => A.comap m)) hfst) ?_
      exact congrArg (fun l => l.map (fun A => A.comap D.topMap))
        (MaxContactStep.callTriple_boundary S s hftS extra keep)
    have r2 : (MaxContactStep.callTriple (S.baseChange L f) t hftT
          (bcExtra S L f s t D extra) keep).boundary
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.topMap) := by
      refine Eq.trans (MaxContactStep.callTriple_boundary (S.baseChange L f) t hftT
        (bcExtra S L f s t D extra) keep) ?_
      exact append_drop_eq_map_comap D.topMap extra (s.boundary s.length)
        (bcExtra S L f s t D extra) (t.boundary t.length) keep hbe htop_bdry
    exact r2.trans r1.symm
  have hTriple : ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).pullbackAlong
        (t.obj t.length)
        (MaxContactStep.callTriple (S.baseChange L f) t hftT
          (bcExtra S L f s t D extra) keep).structMap ι.hom
      = MaxContactStep.callTriple (S.baseChange L f) t hftT (bcExtra S L f s t D extra) keep :=
    markedTriple_mk_congr _ hid.symm rfl hbd.symm
  have hft1 : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.callTriple S s hftS extra keep).structMap := hVc.locallyOfFiniteType
  have hO1 : (MaxContactStep.callTriple S s hftS extra keep).OrderBounded :=
    CallStep.orderBounded_callTriple hstar S hV hm hO s hftS extra keep hVc
  have hD1 : (MaxContactStep.callTriple S s hftS extra keep).DBalanced hft1 :=
    CallStep.dBalanced_callTriple hstar S hV hm hO s hftS extra keep hVc
  have hj1 : j < (MaxContactStep.callTriple S s hftS extra keep).boundary.length :=
    lt_of_lt_of_eq hj (congrArg List.length
      (MaxContactStep.callTriple_boundary S s hftS extra keep)).symm
  have hO1b : ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).OrderBounded :=
    (MarkedTriple.orderBounded_iff _).mpr hOb
  have hlenb : ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).boundary.length
      = (MaxContactStep.callTriple S s hftS extra keep).boundary.length :=
    (congrArg List.length
      (MarkedTriple.baseChange_boundary (MaxContactStep.callTriple S s hftS extra keep) L f)).trans
      (List.length_map _)
  have hj1b :
      j < ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f).boundary.length :=
    lt_of_lt_of_eq hj1 hlenb.symm
  have hbc := hspec.strictPullback_of_baseChange (MaxContactStep.callTriple S s hftS extra keep)
    hVc hP hO1 hD1 hj1 L f hVb hPb hO1b (hDb hVb.locallyOfFiniteType) hj1b
  have hO2 : (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep).OrderBounded :=
    CallStep.orderBounded_callTriple hstar (S.baseChange L f) hV' hm' hO' t hftT
      (bcExtra S L f s t D extra) keep hVc'
  have hD2b : (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep).DBalanced hVc'.locallyOfFiniteType :=
    CallStep.dBalanced_callTriple hstar (S.baseChange L f) hV' hm' hO' t hftT
      (bcExtra S L f s t D extra) keep hVc'
  have hj2 : j < (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep).boundary.length :=
    lt_of_lt_of_eq hj' (congrArg List.length
      (MaxContactStep.callTriple_boundary (S.baseChange L f) t hftT
        (bcExtra S L f s t D extra) keep)).symm
  have hsmRaw := @IsDivisorRedSpec.strictPullback_of_smooth P j (A j) Bp hspec
    ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f) hVb hPb hO1b
    (hDb hVb.locallyOfFiniteType) hj1b (t.obj t.length)
    (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep).structMap
    ι.hom hsmι hsurjι hsnd
    (valid_of_markedTriple_eq hTriple hVc') (prop_dim_of_markedTriple_eq P hTriple hP')
    (orderBounded_of_markedTriple_eq hTriple hO2)
    (dBalanced_of_markedTriple_eq hTriple _ _ hD2b)
    (boundary_length_lt_of_markedTriple_eq hTriple hj2)
  have hsmT : IsStrictPullbackSeq ι.hom
      (A j (MaxContactStep.callTriple (S.baseChange L f) t hftT
        (bcExtra S L f s t D extra) keep)).toBlowupSeq
      (A j ((MaxContactStep.callTriple S s hftS extra keep).baseChange L f)).toBlowupSeq :=
    isStrictPullbackSeq_of_markedTriple_eq (A j) hTriple (HEq.refl ι.hom) hsmRaw
  have hcomp := isStrictPullbackSeq_of_morphism_eq hfst (hsmT.comp hbc)
  have hD'0 := (hcomp.equiv_upper (BlowupData.ofSeq_toSeq_equiv _).symm).equiv_lower
    (BlowupData.ofSeq_toSeq_equiv _).symm
  have hE1 := BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq
    (BlowupData.ofSeq (A j (MaxContactStep.callTriple S s hftS extra keep)).toBlowupSeq)
    (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length) hmk1
  have hE2 := BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq
    (BlowupData.ofSeq (A j (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (bcExtra S L f s t D extra) keep)).toBlowupSeq)
    (t.proj t.length ≫ (S.baseChange L f).structMap) (t.ideal t.length) (S.baseChange L f).mult
    (t.boundary t.length) hmk2
  have hD2 := strictPullbackSeqOfEq hE2.symm hE1.symm hD'0.toStrictPullbackSeq
  have main := isStrictPullbackSeq_of_markedBlowupData_eq heq1.symm heq2.symm
    (MarkedBlowupData.isStrictPullbackSeq_concat_field
      (pullback.fst S.structMap (specMapField S.base L f)) s _ t _ hinv D hD2)
  exact ⟨main.toStrictPullbackSeq⟩

end CallStep

end Hironaka

end
