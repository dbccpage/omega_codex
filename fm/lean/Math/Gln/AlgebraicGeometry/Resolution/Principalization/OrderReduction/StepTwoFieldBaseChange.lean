import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Charts.StrictTransformFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoLoopBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace Hironaka

def IsBaseChangeInherited (P : ℕ → Prop) : Prop :=
  ∀ (R : MarkedTriple.{u}) (L : Type u) [Field L] [CharZero L] (f : R.base →+* L),
    R.Valid → P R.dim →
    (∀ x : ↥R.scheme, orderAt R.ideal x ≤ (R.mult : ℕ∞)) →
    (∀ hft : AlgebraicGeometry.LocallyOfFiniteType R.structMap, R.DBalanced hft) →
      (R.baseChange L f).Valid ∧
      P (R.baseChange L f).dim ∧
      (∀ x : ↥(R.baseChange L f).scheme,
        orderAt (R.baseChange L f).ideal x ≤ (R.mult : ℕ∞)) ∧
      (∀ hft : AlgebraicGeometry.LocallyOfFiniteType (R.baseChange L f).structMap,
        (R.baseChange L f).DBalanced hft)

theorem MarkedTriple.baseChange_boundary_length (S : MarkedTriple.{u}) (L : Type u) [Field L]
    (f : S.base →+* L) :
    (S.baseChange L f).boundary.length = S.boundary.length := by
  have h : (S.baseChange L f).boundary.length
      = (List.map (fun D => D.comap (pullback.fst S.structMap (specMapField S.base L f)))
          S.boundary).length :=
    congrArg List.length (S.baseChange_boundary L f)
  rw [h]
  simp

namespace StepTwoFieldBaseChange₂

private theorem lt_length_nil_append_boundary (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h : (s.boundary s.length).length = S.boundary.length + s.length :=
    s.boundary_length s.length le_rfl
  have h2 : (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
      = S.boundary.length + s.length := by
    simp [h]
  rw [h2]
  omega

private theorem nonempty_strictPullbackSeq_of_length_eq_zero {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSeq X') (s : BlowupSeq X) (ht : t.length = 0) (hs : s.length = 0) :
    Nonempty (StrictPullbackSeq g t s) :=
  ⟨{ comp := fun i hi =>
        eqToHom (congrArg t.obj (show i = 0 by omega)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.obj (show (0 : ℕ) = i by omega))
     comp_zero := by simp
     pullback := fun i hi => absurd hi (by omega)
     length_eq := by rw [ht, hs]
     center_eq := fun i hi => absurd hi (by omega) }⟩

private theorem length_eq_of_strictPullbackSeq
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : MarkedBlowupData p I m E) (t : MarkedBlowupData p' I' m' E')
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq) :
    t.length = s.length := by
  have h := D.length_eq
  rwa [MarkedBlowupData.toMarkedSeq_length, MarkedBlowupData.toMarkedSeq_length] at h

private def compMap
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : MarkedBlowupData p I m E) (t : MarkedBlowupData p' I' m' E')
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ s.obj i :=
  D.comp i (t.le_toBlowupSeq_length hi)

private theorem compMap_zero_comp_isoZero_hom
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : MarkedBlowupData p I m E) (t : MarkedBlowupData p' I' m' E')
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (h0 : 0 ≤ t.length) :
    compMap s t D 0 h0 ≫ s.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

private theorem trackedIdeal_cast {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) (a b : ℕ) (hab : a = b)
    (hh : s.obj a = s.obj b) :
    (MaxContactBody.trackedIdeal s H b).comap (eqToHom hh) = MaxContactBody.trackedIdeal s H a := by
  subst hab
  simp

private theorem trackedIdeal_comap
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (hflat : AlgebraicGeometry.Flat g)
    (s : MarkedBlowupData p I m E) (t : MarkedBlowupData p' I' m' E')
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hNs : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      MaxContactBody.trackedIdeal t (H.comap g) i
        = (MaxContactBody.trackedIdeal s H i).comap (compMap s t D i hi) := by
  have := hflat
  have hlen := length_eq_of_strictPullbackSeq s t D
  intro i
  induction i with
  | zero =>
    intro hi
    rw [MaxContactBody.trackedIdeal_zero, MaxContactBody.trackedIdeal_zero,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      compMap_zero_comp_isoZero_hom s t D hi]
  | succ i ih =>
    intro hi
    have hlt : i < t.length := hi
    have hle : i ≤ t.length := le_of_lt hlt
    have := hNs (i + 1) (by omega)
    have := hNt (i + 1) (by omega)
    have hflati : AlgebraicGeometry.Flat (compMap s t D i hle) :=
      D.flat_comp i (t.le_toBlowupSeq_length hle)
    have := hflati
    have hsq : IsPullback (compMap s t D (i + 1) hi) (t.map i) (s.map i)
        (compMap s t D i hle) := by
      have h := D.pullback i (t.lt_toBlowupSeq_length hlt)
      have key : ∀ (a : t.obj (i + 1) ⟶ t.obj i) (b : s.obj (i + 1) ⟶ s.obj i),
          a = t.map i → b = s.map i →
          IsPullback (compMap s t D (i + 1) hi) a b (compMap s t D i hle) →
          IsPullback (compMap s t D (i + 1) hi) (t.map i) (s.map i) (compMap s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (MarkedBlowupData.toMarkedSeq_blowupMap t i)
        (MarkedBlowupData.toMarkedSeq_blowupMap s i) h
    have hc : t.center i = (s.center i).comap (compMap s t D i hle) := by
      have h := D.center_eq i (t.lt_toBlowupSeq_length hlt)
      have key : ∀ (a : (t.obj i).IdealSheafData) (b : (s.obj i).IdealSheafData),
          a = t.center i → b = s.center i →
          a = b.comap (compMap s t D i hle) →
          t.center i = (s.center i).comap (compMap s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (MarkedBlowupData.toMarkedSeq_center t i)
        (MarkedBlowupData.toMarkedSeq_center s i) h
    have key := comap_strictTransform_of_flat_of_isLocallyNoetherian (s.map i)
      (compMap s t D i hle) (t.map i) (compMap s t D (i + 1) hi) hsq (s.center i)
      (MaxContactBody.trackedIdeal s H i) (s.isBlowup i (by omega))
    rw [MaxContactBody.trackedIdeal_succ, MaxContactBody.trackedIdeal_succ, key, ih hle, hc]

private theorem finalTracked_comap
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (hflat : AlgebraicGeometry.Flat g)
    (s : MarkedBlowupData p I m E) (t : MarkedBlowupData p' I' m' E')
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hNs : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData)
    (top : t.obj t.length ⟶ s.obj s.length)
    (htop : top = compMap s t D t.length le_rfl
      ≫ eqToHom (congrArg s.obj (length_eq_of_strictPullbackSeq s t D))) :
    MaxContactBody.finalTracked t (H.comap g)
      = (MaxContactBody.finalTracked s H).comap top := by
  have h1 := trackedIdeal_comap hflat s t D hNs hNt H t.length le_rfl
  rw [MaxContactBody.finalTracked_eq, MaxContactBody.finalTracked_eq, htop,
    Scheme.IdealSheafData.comap_comp,
    trackedIdeal_cast s H t.length s.length (length_eq_of_strictPullbackSeq s t D)
      (congrArg s.obj (length_eq_of_strictPullbackSeq s t D))]
  exact h1

private theorem nonempty_strictPullbackSeq_callStep
    (hderiv : IsDerivBaseChange.{u}) (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T T' : MarkedTriple.{u}) (hPT : P T.dim) (hPT' : P T'.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structMap (specMapField S.base L f))]
    (hV' : (S.baseChange L f).Valid)
    (hO' : ∀ x : ↥(S.baseChange L f).scheme,
      orderAt (S.baseChange L f).ideal x ≤ ((S.baseChange L f).mult : ℕ∞))
    (hdimS' : (S.baseChange L f).dim ≤ T'.dim)
    (hbc : IsBaseChangeInherited.{u} P)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (t : MarkedBlowupData (S.baseChange L f).structMap (S.baseChange L f).ideal
      (S.baseChange L f).mult (S.baseChange L f).boundary)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.baseChange L f).structMap))
    (D : StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (extra : List (s.obj s.length).IdealSheafData)
    (extra' : List (t.obj t.length).IdealSheafData)
    (hextra' : extra' = extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap)
    (keep j : ℕ)
    (hVc : (MaxContactStep.callTriple S s hftS extra keep).Valid)
    (hVc' : (MaxContactStep.callTriple (S.baseChange L f) t hftT
      (CallStep.bcExtra S L f s t D extra) keep).Valid)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (CallStep.bcExtra S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep : ∀ Dv ∈ (s.boundary s.length).take keep,
      coSupport (s.ideal s.length) S.mult ∩ (Dv.support : Set ↥(s.obj s.length)) = ∅)
    (hsep' : ∀ Dv ∈ (t.boundary t.length).take keep,
      coSupport (t.ideal t.length) (S.baseChange L f).mult ∩
        (Dv.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      (MaxContactBody.callStep hinv T' (fun S' _ i => A i S') (S.baseChange L f) t extra'
        keep j).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S' _ i => A i S') S s extra keep
        j).toMarkedSeq.toBlowupSeq) := by
  subst hextra'
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hdim := hstar.callTriple_dim_le hV s hftS extra keep hdimS
  have hdim2 := hstar.callTriple_dim_le hV' t hftT (CallStep.bcExtra S L f s t D extra) keep hdimS'
  have hP := hmono _ _ hdim hPT
  have hP2 := hmono _ _ hdim2 hPT'
  have hOb0 : ∀ x : ↥(MaxContactStep.callTriple S s hftS extra keep).scheme,
      orderAt (MaxContactStep.callTriple S s hftS extra keep).ideal x
        ≤ ((MaxContactStep.callTriple S s hftS extra keep).mult : ℕ∞) :=
    (MarkedTriple.orderBounded_iff _).mp
      (CallStep.orderBounded_callTriple hstar S hV hm hO s hftS extra keep hVc)
  have hDb0 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.callTriple S s hftS extra keep).structMap,
      (MaxContactStep.callTriple S s hftS extra keep).DBalanced hft :=
    fun _ => CallStep.dBalanced_callTriple hstar S hV hm hO s hftS extra keep hVc
  obtain ⟨hVb, hPb, hOb, hDb⟩ :=
    hbc (MaxContactStep.callTriple S s hftS extra keep) L f hVc hP hOb0 hDb0
  exact CallStep.isStrictPullbackSeq_callStep_baseChange S L f s t D hderiv hstar hinv P A B j
    (hspec j) T T' extra keep hftS hftT hV hm hO
    (StepTwoBaseChange₂.isLocallyNoetherian_obj hstar S hV s) hV' hO'
    (StepTwoBaseChange₂.isLocallyNoetherian_obj hstar (S.baseChange L f) hV' t) hdim hP hVc hj hsep
    hdim2 hP2 hVc' hj' hsep' hVb hPb hOb hDb

private theorem nonempty_strictPullbackSeq_stepTwoLoop
    (hderiv : IsDerivBaseChange.{u}) (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T T' : MarkedTriple.{u}) (hPT : P T.dim) (hPT' : P T'.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structMap (specMapField S.base L f))]
    (hV' : (S.baseChange L f).Valid)
    (hO' : ∀ x : ↥(S.baseChange L f).scheme,
      orderAt (S.baseChange L f).ideal x ≤ ((S.baseChange L f).mult : ℕ∞))
    (hdimS' : (S.baseChange L f).dim ≤ T'.dim)
    (hbc : IsBaseChangeInherited.{u} P) :
    ∀ j : ℕ, j ≤ S.boundary.length →
      Nonempty (StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
        (MaxContactBody.stepTwoLoop hinv T' (fun S' _ i => A i S')
          (S.baseChange L f) j).toMarkedSeq.toBlowupSeq
        (MaxContactBody.stepTwoLoop hinv T (fun S' _ i => A i S') S
          j).toMarkedSeq.toBlowupSeq) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [MaxContactStep.stepTwoLoop_zero, MaxContactStep.stepTwoLoop_zero]
    exact nonempty_strictPullbackSeq_of_length_eq_zero _ _ _
      (emptyMarkedData_toMarkedSeq_length _ _ _ _) (emptyMarkedData_toMarkedSeq_length _ _ _ _)
  | succ j ih =>
    intro hj
    obtain ⟨D⟩ := ih (by omega)
    rw [MaxContactStep.stepTwoLoop_succ, MaxContactStep.stepTwoLoop_succ]
    have hftS := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar S hV
      (MaxContactBody.stepTwoLoop hinv T (fun S' _ i => A i S') S j) _ le_rfl
    have hftT := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar (S.baseChange L f) hV'
      (MaxContactBody.stepTwoLoop hinv T' (fun S' _ i => A i S') (S.baseChange L f) j) _ le_rfl
    exact nonempty_strictPullbackSeq_callStep hderiv hstar hinv P hmono A B hspec T T' hPT hPT' S
      hV hO hdimS L f hV' hO' hdimS' hbc _ _ hftS hftT D [] [] rfl 0 j
      (StepTwoBaseChange₂.valid_callTriple_nil hstar S hV _ hftS)
      (StepTwoBaseChange₂.valid_callTriple_nil hstar (S.baseChange L f) hV' _ hftT)
      (lt_length_nil_append_boundary S _ j (by omega))
      (lt_length_nil_append_boundary (S.baseChange L f) _ j
        (by rw [MarkedTriple.baseChange_boundary_length]; omega))
      (StepTwoBaseChange₂.sep_take_zero S _) (StepTwoBaseChange₂.sep_take_zero (S.baseChange L f) _)

private theorem isStrictPullbackSeq_finalCallStep
    (hderiv : IsDerivBaseChange.{u}) (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T T' : MarkedTriple.{u}) (hPT : P T.dim) (hPT' : P T'.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structMap (specMapField S.base L f))]
    (hV' : (S.baseChange L f).Valid)
    (hO' : ∀ x : ↥(S.baseChange L f).scheme,
      orderAt (S.baseChange L f).ideal x ≤ ((S.baseChange L f).mult : ℕ∞))
    (hdimS' : (S.baseChange L f).dim ≤ T'.dim)
    (hbc : IsBaseChangeInherited.{u} P)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H])
    (hH' : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.baseChange L f).structMap],
      IsAdmissibleHypersurface (S.baseChange L f).base (S.baseChange L f).structMap
        (S.baseChange L f).ideal (S.baseChange L f).mult
        (H.comap (pullback.fst S.structMap (specMapField S.base L f))))
    (hH'snc : CoordinatesDef2 (S.baseChange L f).structMap
      [H.comap (pullback.fst S.structMap (specMapField S.base L f))])
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (t : MarkedBlowupData (S.baseChange L f).structMap (S.baseChange L f).ideal
      (S.baseChange L f).mult (S.baseChange L f).boundary)
    (D : StrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hsep : ∀ Dv ∈ (s.boundary s.length).take S.boundary.length,
      coSupport (s.ideal s.length) S.mult ∩ (Dv.support : Set ↥(s.obj s.length)) = ∅)
    (hsep' : ∀ Dv ∈ (t.boundary t.length).take S.boundary.length,
      coSupport (t.ideal t.length) (S.baseChange L f).mult ∩
        (Dv.support : Set ↥(t.obj t.length)) = ∅) :
    IsStrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      (MaxContactBody.callStep hinv T' (fun S' _ i => A i S') (S.baseChange L f) t
        [MaxContactBody.finalTracked t
          (H.comap (pullback.fst S.structMap (specMapField S.base L f)))]
        S.boundary.length 0).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S' _ i => A i S') S s
        [MaxContactBody.finalTracked s H] S.boundary.length 0).toMarkedSeq.toBlowupSeq := by
  have := hV.locallyOfFiniteType
  have := hV'.locallyOfFiniteType
  have hlen : (S.baseChange L f).boundary.length = S.boundary.length :=
    MarkedTriple.baseChange_boundary_length S L f
  have hftS := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar S hV s _ le_rfl
  have hftT := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar (S.baseChange L f) hV' t _
    le_rfl
  have hNs := StepTwoBaseChange₂.isLocallyNoetherian_obj hstar S hV s
  have hNt := StepTwoBaseChange₂.isLocallyNoetherian_obj hstar (S.baseChange L f) hV' t
  have htop : CallStep.bcTopMap S L f s t D
      = compMap s t D t.length le_rfl
        ≫ eqToHom (congrArg s.obj (length_eq_of_strictPullbackSeq s t D)) :=
    D.topMap_eq
  have hE : (MaxContactBody.finalTracked s H).comap (CallStep.bcTopMap S L f s t D)
      = MaxContactBody.finalTracked t
        (H.comap (pullback.fst S.structMap (specMapField S.base L f))) :=
    (finalTracked_comap
      ‹AlgebraicGeometry.Flat (pullback.fst S.structMap (specMapField S.base L f))›
      s t D hNs hNt H (CallStep.bcTopMap S L f s t D) htop).symm
  have hbcx : CallStep.bcExtra S L f s t D [MaxContactBody.finalTracked s H]
      = [MaxContactBody.finalTracked t
          (H.comap (pullback.fst S.structMap (specMapField S.base L f)))] := by
    show [(MaxContactBody.finalTracked s H).comap (CallStep.bcTopMap S L f s t D)] = _
    rw [hE]
  have hsncS : CoordinatesDef2 (s.proj s.length ≫ S.structMap)
      ([MaxContactBody.finalTracked s H] ++ (s.boundary s.length).drop S.boundary.length) := by
    rw [MaxContactBody.finalTracked_eq]
    exact orderReduction_lemma14 hstar S hV hO H hH s
      (MaxContactStepTwo.orderReduction_lemma15 S s H hHsnc) s.length le_rfl
  have hsncT : CoordinatesDef2 (t.proj t.length ≫ (S.baseChange L f).structMap)
      (CallStep.bcExtra S L f s t D [MaxContactBody.finalTracked s H] ++
        (t.boundary t.length).drop S.boundary.length) := by
    rw [hbcx, MaxContactBody.finalTracked_eq, ← hlen]
    exact orderReduction_lemma14 hstar (S.baseChange L f) hV' hO'
      (H.comap (pullback.fst S.structMap (specMapField S.base L f))) hH' t
      (MaxContactStepTwo.orderReduction_lemma15 (S.baseChange L f) t
        (H.comap (pullback.fst S.structMap (specMapField S.base L f))) hH'snc) t.length le_rfl
  have hVcS := MaxContactStepTwo.valid_callTriple hstar S hV s hftS
    [MaxContactBody.finalTracked s H] S.boundary.length hsncS
  have hVcT := MaxContactStepTwo.valid_callTriple hstar (S.baseChange L f) hV' t hftT
    (CallStep.bcExtra S L f s t D [MaxContactBody.finalTracked s H]) S.boundary.length hsncT
  obtain ⟨D2⟩ := nonempty_strictPullbackSeq_callStep hderiv hstar hinv P hmono A B hspec T T' hPT
    hPT' S hV hO hdimS L f hV' hO' hdimS' hbc s t hftS hftT D [MaxContactBody.finalTracked s H]
    [MaxContactBody.finalTracked t
      (H.comap (pullback.fst S.structMap (specMapField S.base L f)))]
    hbcx.symm S.boundary.length 0 hVcS hVcT (by simp) (by simp [CallStep.bcExtra]) hsep hsep'
  exact D2.isStrictPullbackSeq

theorem isStrictPullbackSeq_stepTwo_baseChange
    (hderiv : IsDerivBaseChange.{u}) (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T T' : MarkedTriple.{u}) (hPT : P T.dim) (hPT' : P T'.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdimS : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structMap (specMapField S.base L f))]
    (hV' : (S.baseChange L f).Valid)
    (hO' : ∀ x : ↥(S.baseChange L f).scheme,
      orderAt (S.baseChange L f).ideal x ≤ ((S.baseChange L f).mult : ℕ∞))
    (hdim' : (S.baseChange L f).dim ≤ T'.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H])
    (hH' : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.baseChange L f).structMap],
      IsAdmissibleHypersurface (S.baseChange L f).base (S.baseChange L f).structMap
        (S.baseChange L f).ideal (S.baseChange L f).mult
        (H.comap (pullback.fst S.structMap (specMapField S.base L f))))
    (hH'snc : CoordinatesDef2 (S.baseChange L f).structMap
      [H.comap (pullback.fst S.structMap (specMapField S.base L f))])
    (hbc : IsBaseChangeInherited.{u} P) :
    IsStrictPullbackSeq (pullback.fst S.structMap (specMapField S.base L f))
      (MaxContactBody.stepTwo hinv T' (fun S' _ i => A i S') (S.baseChange L f)
        (H.comap (pullback.fst S.structMap
          (specMapField S.base L f)))).toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq := by
  have hlen : (S.baseChange L f).boundary.length = S.boundary.length :=
    MarkedTriple.baseChange_boundary_length S L f
  obtain ⟨D⟩ := nonempty_strictPullbackSeq_stepTwoLoop hderiv hstar hinv P hmono A B hspec T T'
    hPT hPT' S hV hO hdimS L f hV' hO' hdim' hbc S.boundary.length le_rfl
  have hFacts := StepTwoBaseChange₂.stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A B hspec T hPT
    S hV hO hdimS H hHsnc S.boundary.length le_rfl
  have hFacts' := StepTwoBaseChange₂.stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A B hspec T'
    hPT' (S.baseChange L f) hV' hO' hdim'
    (H.comap (pullback.fst S.structMap (specMapField S.base L f))) hH'snc
    (S.baseChange L f).boundary.length le_rfl
  rw [hlen] at hFacts'
  rw [MaxContactStep.stepTwo_eq_callStep, MaxContactStep.stepTwo_eq_callStep, hlen]
  exact isStrictPullbackSeq_finalCallStep hderiv hstar hinv P hmono A B hspec T T' hPT hPT' S hV
    hO hdimS L f hV' hO' hdim' hbc H hH hHsnc hH' hH'snc
    (MaxContactBody.stepTwoLoop hinv T (fun S' _ i => A i S') S S.boundary.length)
    (MaxContactBody.stepTwoLoop hinv T' (fun S' _ i => A i S') (S.baseChange L f)
      S.boundary.length)
    D (StepTwoBaseChange₂.sep_take_of_topSep S _ S.boundary.length hFacts.1)
    (StepTwoBaseChange₂.sep_take_of_topSep (S.baseChange L f) _ S.boundary.length hFacts'.1)

end StepTwoFieldBaseChange₂

end Hironaka

end
