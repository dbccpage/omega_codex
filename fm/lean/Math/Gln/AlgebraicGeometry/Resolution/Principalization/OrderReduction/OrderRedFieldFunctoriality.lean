import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallStrictPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.ChartMapProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoverContactCharts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectA
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.SmoothBaseChangeDescent
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoFieldBaseChange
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

namespace AdmissibleFieldBaseChange₂

def trimBaseHom (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (MaxContactBody.trim T).base →+* L := f

def coverBaseHom (A : MarkedTriple.{u}) (hv : A.Valid) (L : Type u) [Field L]
    (f : A.base →+* L) : (MaxContactStep.coverTriple A hv).base →+* L := f

theorem coverTriple_structMap_eq (T : MarkedTriple.{u}) (hv : T.Valid) :
    (MaxContactStep.coverTriple T hv).structMap = MaxContactStep.coverMap T hv ≫ T.structMap :=
  MaxContactStep.coverTriple_structMap T hv

theorem surjective_baseChange_fst (T : MarkedTriple.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.structMap (specMapField T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.structMap (specMapField T.base L f)).flip
    (Hironaka.specMapField_surjective T.base L f)

theorem coSupport_baseChange_eq_empty (T : MarkedTriple.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (hord : ∀ y : ↥(T.baseChange L f).scheme,
      orderAt (T.baseChange L f).ideal y
        = orderAt T.ideal ((pullback.fst T.structMap (specMapField T.base L f)) y))
    (hemp : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    coSupport (T.baseChange L f).ideal T.mult = (∅ : Set ↥(T.baseChange L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (mem_coSupport_iff (T.baseChange L f).ideal T.mult y).1 hy
  rw [hord y] at h1
  have h2 : (pullback.fst T.structMap (specMapField T.base L f)) y ∈ coSupport T.ideal T.mult :=
    (mem_coSupport_iff T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def BaseChangeValid : Prop :=
  ∀ (T : MarkedTriple.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.Valid → (T.baseChange L f).Valid

def BaseChangeOrder : Prop :=
  ∀ (T : MarkedTriple.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.Valid → ∀ y : ↥(T.baseChange L f).scheme,
      orderAt (T.baseChange L f).ideal y
        = orderAt T.ideal ((pullback.fst T.structMap (specMapField T.base L f)) y)

def BaseChangeAdmissible : Prop :=
  ∀ (S : MarkedTriple.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.Valid → (S.baseChange L f).Valid →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
        IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H) →
      CoordinatesDef2 S.structMap [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.baseChange L f).structMap],
          IsAdmissibleHypersurface (S.baseChange L f).base (S.baseChange L f).structMap
            (S.baseChange L f).ideal (S.baseChange L f).mult
            (H.comap (pullback.fst S.structMap (specMapField S.base L f)))) ∧
        CoordinatesDef2 (S.baseChange L f).structMap
          [H.comap (pullback.fst S.structMap (specMapField S.base L f))])

private theorem comp_assoc_eq_of_eq_comp {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem coverComparison_condition (A : MarkedTriple.{u}) (hv : A.Valid) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (MaxContactStep.coverTriple A hv).structMap
          (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))
        ≫ MaxContactStep.coverMap A hv) ≫ A.structMap
      = pullback.snd (MaxContactStep.coverTriple A hv).structMap
          (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))
        ≫ specMapField A.base L f :=
  comp_assoc_eq_of_eq_comp
    (pullback.fst (MaxContactStep.coverTriple A hv).structMap
      (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)))
    (MaxContactStep.coverTriple A hv).structMap
    (MaxContactStep.coverMap A hv)
    A.structMap
    (pullback.snd (MaxContactStep.coverTriple A hv).structMap
      (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)))
    (specMapField A.base L f)
    (coverTriple_structMap_eq A hv)
    pullback.condition

def coverComparison (A : MarkedTriple.{u}) (hv : A.Valid) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).scheme ⟶
      (A.baseChange L f).scheme :=
  pullback.lift
    (pullback.fst (MaxContactStep.coverTriple A hv).structMap
        (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))
      ≫ MaxContactStep.coverMap A hv)
    (pullback.snd (MaxContactStep.coverTriple A hv).structMap
      (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)))
    (coverComparison_condition A hv L f)

abbrev chartFiber (A : MarkedTriple.{u}) (hv : A.Valid) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.baseChange L f).Valid) : Scheme.{u} :=
  pullback (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)

private theorem decide_eq_true_iff_self (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem not_decide_eq_true_iff_not (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem nontrivialPart_eq_filter {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    MarkedTriple.nontrivialPart E = List.filter q E := by
  unfold MarkedTriple.nontrivialPart
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact not_decide_eq_true_iff_not _ _

private theorem filter_map_comap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem filter_eq_map_filter_of_nontrivialPart_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (hEE : MarkedTriple.nontrivialPart (List.map (fun D => D.comap g) E)
      = MarkedTriple.nontrivialPart E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact comap_ne_top_iff_of_surjective g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← nontrivialPart_eq_filter hq (List.map (fun D => D.comap g) E),
      ← nontrivialPart_eq_filter hq E']
    exact hEE
  rw [← h1]
  exact filter_map_comap g p q hpq E

theorem trim_withBoundary_baseChange (T : MarkedTriple.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.baseChange L f).scheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E') :
    MaxContactBody.trim ((T.baseChange L f).withBoundary E')
      = (MaxContactBody.trim T).baseChange L (trimBaseHom T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.structMap (specMapField T.base L f)) :=
    surjective_baseChange_fst T L f
  have hb : (MaxContactBody.trim ((T.baseChange L f).withBoundary E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.structMap (specMapField T.base L f)))
          (MaxContactBody.trim T).boundary := by
    rw [MaxContactBody.trim_boundary, MaxContactBody.trim_boundary,
      MarkedTriple.withBoundary_boundary]
    refine filter_eq_map_filter_of_nontrivialPart_eq
      (pullback.fst T.structMap (specMapField T.base L f)) ?_ ?_ ?_
    · intro _
      exact decide_eq_true_iff_self _ _
    · intro _
      exact decide_eq_true_iff_self _ _
    · have h := (MarkedTriple.boundaryEquiv_iff ((T.baseChange L f).boundary) E').mp hE
      rw [MarkedTriple.baseChange_boundary] at h
      exact h
  exact congrArg (fun E : List (T.baseChange L f).scheme.IdealSheafData =>
    (T.baseChange L f).withBoundary E) hb

private theorem comap_comap_comap {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem map_comap_comap_comap {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D Es ih => simp only [List.map_cons, comap_comap_comap, ih]

private theorem comap_eq_comap_of_comp_eq {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [comap_comap_comap, comap_comap_comap, hk]

private theorem map_comap_eq_map_comap_of_comp_eq {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [map_comap_comap_comap, map_comap_comap_comap, hk]

private theorem comp_structMap_eq_of_comp_eq {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem comp_comp_eq_comp_comp {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem markedTriple_mk_eq (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    MarkedTriple.mk k Y q I m E = MarkedTriple.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem pullbackAlong_chartFiber_eq (hderiv : IsDerivBaseChange.{u})
    (A : MarkedTriple.{u}) (hv : A.Valid) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.baseChange L f).Valid) :
    (MaxContactStep.coverTriple (A.baseChange L f) hv').pullbackAlong
        (chartFiber A hv L f hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)
          ≫ (MaxContactStep.coverTriple (A.baseChange L f) hv').structMap)
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))
      = ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).pullbackAlong
        (chartFiber A hv L f hv')
        (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)
          ≫ ((MaxContactStep.coverTriple A hv).baseChange L
              (coverBaseHom A hv L f)).structMap)
        (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f)) := by
  have hcf : coverComparison A hv L f ≫ pullback.fst A.structMap (specMapField A.base L f)
      = pullback.fst (MaxContactStep.coverTriple A hv).structMap
          (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))
        ≫ MaxContactStep.coverMap A hv := by
    unfold coverComparison
    exact pullback.lift_fst _ _ _
  have hcs : coverComparison A hv L f ≫ (A.baseChange L f).structMap
      = ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).structMap := by
    simp only [MarkedTriple.baseChange_structMap]
    unfold coverComparison
    exact pullback.lift_snd _ _ _
  have hT : MaxContactStep.tunedIdeal (A.baseChange L f) hv'
      = (MaxContactStep.tunedIdeal A hv).comap
        (pullback.fst A.structMap (specMapField A.base L f)) := by
    have : CharZero A.base := hv.charZero
    have : AlgebraicGeometry.Smooth A.structMap := hv.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.structMap := hv.locallyOfFiniteType
    have : AlgebraicGeometry.Smooth (pullback.snd A.structMap (specMapField A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.structMap (specMapField A.base L f)) := hv'.locallyOfFiniteType
    exact tuned_comap_of_isPullback hderiv A.base L f A.structMap
      (pullback.snd A.structMap (specMapField A.base L f))
      (pullback.fst A.structMap (specMapField A.base L f))
      (IsPullback.of_hasPullback A.structMap (specMapField A.base L f)) A.ideal A.mult
  have hkey :
      pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)
          ≫ MaxContactStep.coverMap (A.baseChange L f) hv'
            ≫ pullback.fst A.structMap (specMapField A.base L f)
        = pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)
          ≫ pullback.fst (MaxContactStep.coverTriple A hv).structMap
              (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))
            ≫ MaxContactStep.coverMap A hv :=
    comp_comp_eq_comp_comp _ _ _ _ (coverComparison A hv L f) _ _ pullback.condition hcf
  have hI1 : (MaxContactStep.coverTriple (A.baseChange L f) hv').ideal
      = ((MaxContactStep.tunedIdeal A hv).comap
          (pullback.fst A.structMap (specMapField A.base L f))).comap
        (MaxContactStep.coverMap (A.baseChange L f) hv') := by
    rw [MaxContactStep.coverTriple_ideal, hT]
    exact rfl
  have hI2 : ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).ideal
      = ((MaxContactStep.tunedIdeal A hv).comap (MaxContactStep.coverMap A hv)).comap
        (pullback.fst (MaxContactStep.coverTriple A hv).structMap
          (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))) := by
    rw [MarkedTriple.baseChange_ideal, MaxContactStep.coverTriple_ideal]
    exact rfl
  have hE1 : (MaxContactStep.coverTriple (A.baseChange L f) hv').boundary
      = List.map (fun D => D.comap (MaxContactStep.coverMap (A.baseChange L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.structMap (specMapField A.base L f)))
          A.boundary) := by
    rw [MaxContactStep.coverTriple_boundary, MarkedTriple.baseChange_boundary]
    exact rfl
  have hE2 : ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (MaxContactStep.coverTriple A hv).structMap
              (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))))
        (List.map (fun D => D.comap (MaxContactStep.coverMap A hv)) A.boundary) := by
    rw [MarkedTriple.baseChange_boundary, MaxContactStep.coverTriple_boundary]
    exact rfl
  have hsm :
      pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)
          ≫ (MaxContactStep.coverTriple (A.baseChange L f) hv').structMap
        = pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)
          ≫ ((MaxContactStep.coverTriple A hv).baseChange L
              (coverBaseHom A hv L f)).structMap :=
    comp_structMap_eq_of_comp_eq _ _ _ _ _ _ _
      (MaxContactStep.coverTriple_structMap (A.baseChange L f) hv') hcs pullback.condition
  have hide :
      (MaxContactStep.coverTriple (A.baseChange L f) hv').ideal.comap
          (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f))
        = ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).ideal.comap
          (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)) :=
    comap_eq_comap_of_comp_eq _ _ _ _ _ _ _ _ _ hI1 hI2 hkey
  have hbd :
      List.map
          (fun D => D.comap (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))
          (MaxContactStep.coverTriple (A.baseChange L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))
          ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).boundary :=
    map_comap_eq_map_comap_of_comp_eq _ _ _ _ _ _ _ _ _ hE1 hE2 hkey
  exact markedTriple_mk_eq L (chartFiber A hv L f hv') _ _ _ _
    (MaxContactStep.coverTriple (A.baseChange L f) hv').mult _ _ hsm hide hbd

private theorem flat_fst_of_isPullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem surjective_fst_of_isPullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem smooth_fst_of_isPullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem isPullback_congr_hom {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd snd' : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : snd' = snd) (ha : a = a') : CategoryTheory.IsPullback fst snd' a' b := by
  subst hs
  subst ha
  exact h

private theorem isPullback_coverComparison (A : MarkedTriple.{u}) (hv : A.Valid)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (MaxContactStep.coverTriple A hv).structMap
        (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)))
      (coverComparison A hv L f)
      (MaxContactStep.coverMap A hv)
      (pullback.fst A.structMap (specMapField A.base L f)) := by
  have hfst : coverComparison A hv L f ≫ pullback.fst A.structMap (specMapField A.base L f)
      = pullback.fst (MaxContactStep.coverTriple A hv).structMap
          (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))
        ≫ MaxContactStep.coverMap A hv := pullback.lift_fst _ _ _
  have hsnd : coverComparison A hv L f ≫ pullback.snd A.structMap (specMapField A.base L f)
      = pullback.snd (MaxContactStep.coverTriple A hv).structMap
          (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.structMap (specMapField A.base L f))
  exact isPullback_congr_hom
    (CategoryTheory.IsPullback.of_hasPullback (MaxContactStep.coverTriple A hv).structMap
      (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)))
    hsnd (coverTriple_structMap_eq A hv)

private theorem valid_withBoundary_singleton (S : MarkedTriple.{u}) (hV : S.Valid)
    (H : S.scheme.IdealSheafData) (hsnc : CoordinatesDef2 S.structMap [H]) :
    (S.withBoundary [H]).Valid :=
  ⟨hV.charZero, hV.locallyOfFiniteType, hV.nonzeroOnComponents, hV.one_le_mult,
    hV.quasiCompact, hV.smooth, hsnc⟩

private theorem isStrictPullbackSeq_descend_of_cover
    {XA XB XC XC' XCb XQ : Scheme.{u}}
    (hh : XB ⟶ XA) (g : XC ⟶ XA) (g' : XC' ⟶ XB) (p : XCb ⟶ XB) (pA : XCb ⟶ XC)
    (q₁ : XQ ⟶ XC') (q₂ : XQ ⟶ XCb)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (hsg' : AlgebraicGeometry.Surjective g')
    (hsq1 : q₁ ≫ g' = q₂ ≫ p) (hsq2 : p ≫ hh = pA ≫ g)
    (u : BlowupSeq XQ) (sB : BlowupSeq XC') (sCb : BlowupSeq XCb) (sA : BlowupSeq XC)
    (dA : BlowupSeq XA) (dB : BlowupSeq XB)
    (hX : IsStrictPullbackSeq q₁ u sB) (hY : IsStrictPullbackSeq q₂ u sCb)
    (hZ : IsStrictPullbackSeq pA sCb sA)
    (hdA : IsStrictPullbackSeq g sA dA) (hdB : IsStrictPullbackSeq g' sB dB) :
    IsStrictPullbackSeq hh dB dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := hsg'
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have hsc : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have M1 : IsStrictPullbackSeq (q₁ ≫ g') u dB := hX.comp hdB
  have M2 : IsStrictPullbackSeq (q₂ ≫ (pA ≫ g)) u dA := hY.comp (hZ.comp hdA)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (pA ≫ g) := by
    rw [hsq1, Category.assoc, hsq2]
  have M2' : IsStrictPullbackSeq ((q₁ ≫ g') ≫ hh) u dA := M2.congr_hom hcomp.symm
  have M3 : IsStrictPullbackSeq (q₁ ≫ g') u (dA.baseChangeSeq hh) := M2'.cancelBaseChange
  have heqv : dB.Equiv (dA.baseChangeSeq hh) := M1.descend M3 (BlowupSeq.equiv_refl u)
  exact (isStrictPullbackSeq_baseChangeSeq dA hh).equiv_upper heqv.symm

private theorem isStrictPullbackSeq_chart_baseChange
    (hderiv : IsDerivBaseChange.{u}) (hstar : _root_.Hironaka.StarFacts.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Fam : ℕ → Principalization.{u}) (Bp : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (Fam j) Bp)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hbcV : BaseChangeValid.{u}) (hbcO : BaseChangeOrder.{u}) (hbcA : BaseChangeAdmissible.{u})
    (A : MarkedTriple.{u}) (hv : A.Valid) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (hflat : AlgebraicGeometry.Flat (pullback.fst (MaxContactStep.coverTriple A hv).structMap
      (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))))
    (hHyp : MaxContactFunctor.Hyp P A) (hHyp' : MaxContactFunctor.Hyp P (A.baseChange L f))
    (hdimChart : ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).dim
      ≤ (A.baseChange L f).dim) :
    IsStrictPullbackSeq
      (pullback.fst (MaxContactStep.coverTriple A hv).structMap
        (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)))
      (MaxContactBody.stepTwo hinv (A.baseChange L f) (fun S' _ i => Fam i S')
        ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f))
        ((MaxContactStep.coverContact A hv).comap
          (pullback.fst (MaxContactStep.coverTriple A hv).structMap
            (specMapField (MaxContactStep.coverTriple A hv).base L
              (coverBaseHom A hv L f))))).toMarkedSeq.toBlowupSeq
      (MaxContactStep.coverSeq A hv hinv (MaxContactFunctor.lowerFamily Fam A)).toSeq := by
  have := hflat
  have hVC : (MaxContactStep.coverTriple A hv).Valid :=
    MaxContactStepTwo.valid_coverTriple hstar P A hHyp
  have hVCb : ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).Valid :=
    hbcV (MaxContactStep.coverTriple A hv) L (coverBaseHom A hv L f) hVC
  have hadm := hbcA (MaxContactStep.coverTriple A hv) L (coverBaseHom A hv L f) hVC hVCb
    (MaxContactStep.coverContact A hv)
    (MaxContactStepTwo.isAdmissibleHypersurface_coverContact hstar P A hHyp)
    (MaxContactStepTwo.orderReduction_lemma11 hstar P A hHyp)
  have hO' : ∀ x : ↥((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).scheme,
      orderAt ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).ideal x
        ≤ ((((MaxContactStep.coverTriple A hv).baseChange L
            (coverBaseHom A hv L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [hbcO (MaxContactStep.coverTriple A hv) L (coverBaseHom A hv L f) hVC x]
    exact MaxContactStepTwo.orderAt_coverTriple_ideal_le hstar P A hHyp _
  exact StepTwoFieldBaseChange₂.isStrictPullbackSeq_stepTwo_baseChange hderiv hstar hinv P hmono Fam Bp hspec
    A (A.baseChange L f) hHyp.dim_prop hHyp'.dim_prop
    (MaxContactStep.coverTriple A hv) hVC
    (MaxContactStepTwo.orderAt_coverTriple_ideal_le hstar P A hHyp)
    (StarCover.coverTriple_dim_le A hv) L (coverBaseHom A hv L f) hVCb hO' hdimChart
    (MaxContactStep.coverContact A hv)
    (MaxContactStepTwo.isAdmissibleHypersurface_coverContact hstar P A hHyp)
    (MaxContactStepTwo.orderReduction_lemma11 hstar P A hHyp)
    hadm.1 hadm.2 hinherit

theorem isStrictPullbackSeq_coverSeq_baseChange
    (hstar : _root_.Hironaka.StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u})
    (hMC : StepTwoBaseChange₂.TunedMaxContactInvariant.{u}) (hAdm : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hderiv : IsDerivBaseChange.{u})
    (hbcV : BaseChangeValid.{u}) (hbcO : BaseChangeOrder.{u}) (hbcA : BaseChangeAdmissible.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Fam : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (Fam j) B)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hcff : MaxContactFunctor.CoverFaithfullyFlat.{u} P)
    (A : MarkedTriple.{u}) (hv : A.Valid)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.structMap (specMapField A.base L f))]
    (hv' : (A.baseChange L f).Valid)
    (hHyp : MaxContactFunctor.Hyp P A)
    (hHyp' : MaxContactFunctor.Hyp P (A.baseChange L f))
    (hdimChart :
      ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).dim
        ≤ (A.baseChange L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)
        ≫ ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).structMap))
    (hQdim : schemeDim (chartFiber A hv L f hv') ≤ (A.baseChange L f).dim)
    (d : BlowupData A.scheme) (d' : BlowupData (A.baseChange L f).scheme)
    (hd : IsStrictPullbackSeq (MaxContactStep.coverMap A hv)
      (MaxContactStep.coverSeq A hv hinv (MaxContactFunctor.lowerFamily Fam A)).toSeq d.toSeq)
    (hd' : IsStrictPullbackSeq (MaxContactStep.coverMap (A.baseChange L f) hv')
      (MaxContactStep.coverSeq (A.baseChange L f) hv' hinv
        (MaxContactFunctor.lowerFamily Fam (A.baseChange L f))).toSeq d'.toSeq) :
    IsStrictPullbackSeq (pullback.fst A.structMap (specMapField A.base L f)) d'.toSeq d.toSeq := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.structMap (specMapField A.base L f)) :=
    inferInstance
  have hVCA : (MaxContactStep.coverTriple A hv).Valid :=
    MaxContactStepTwo.valid_coverTriple hstar P A hHyp
  have hVC1 : (MaxContactStep.coverTriple (A.baseChange L f) hv').Valid :=
    MaxContactStepTwo.valid_coverTriple hstar P (A.baseChange L f) hHyp'
  have hVS2 : ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).Valid :=
    hbcV (MaxContactStep.coverTriple A hv) L (coverBaseHom A hv L f) hVCA
  have hsqc := isPullback_coverComparison A hv L f
  have hfg : AlgebraicGeometry.Flat (MaxContactStep.coverMap A hv) :=
    MaxContactStep.flat_coverMap_of_valid A hv
  have hsg : AlgebraicGeometry.Surjective (MaxContactStep.coverMap A hv) := (hcff A hHyp).1
  have hsmg : AlgebraicGeometry.Smooth (MaxContactStep.coverMap A hv) :=
    MaxContactStep.smooth_coverMap_of_valid A hv
  have hfg' : AlgebraicGeometry.Flat (MaxContactStep.coverMap (A.baseChange L f) hv') :=
    MaxContactStep.flat_coverMap_of_valid (A.baseChange L f) hv'
  have hsg' : AlgebraicGeometry.Surjective (MaxContactStep.coverMap (A.baseChange L f) hv') :=
    (hcff (A.baseChange L f) hHyp').1
  have hsmg' : AlgebraicGeometry.Smooth (MaxContactStep.coverMap (A.baseChange L f) hv') :=
    MaxContactStep.smooth_coverMap_of_valid (A.baseChange L f) hv'
  have hfpA : AlgebraicGeometry.Flat (pullback.fst (MaxContactStep.coverTriple A hv).structMap
      (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))) :=
    flat_fst_of_isPullback hsqc hfA
  have hfp : AlgebraicGeometry.Flat (coverComparison A hv L f) :=
    flat_fst_of_isPullback hsqc.flip hfg
  have hsp : AlgebraicGeometry.Surjective (coverComparison A hv L f) :=
    surjective_fst_of_isPullback hsqc.flip hsg
  have hsmp : AlgebraicGeometry.Smooth (coverComparison A hv L f) :=
    smooth_fst_of_isPullback hsqc.flip hsmg
  have norms_le_uniformBound : CategoryTheory.IsPullback
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have hfl1 := flat_fst_of_isPullback norms_le_uniformBound hfp
  have hsu1 := surjective_fst_of_isPullback norms_le_uniformBound hsp
  have hsm1 := smooth_fst_of_isPullback norms_le_uniformBound hsmp
  have hfl2 := flat_fst_of_isPullback norms_le_uniformBound.flip hfg'
  have hsu2 := surjective_fst_of_isPullback norms_le_uniformBound.flip hsg'
  have hsm2 := smooth_fst_of_isPullback norms_le_uniformBound.flip hsmg'
  have hT : CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      = CallStep.pbTriple ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f))
        (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f)) :=
    pullbackAlong_chartFiber_eq hderiv A hv L f hv'
  have hVQ2 : (CallStep.pbTriple
      ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f))
      (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
        (coverComparison A hv L f))).Valid :=
    @OrderRed.CorrectnessInputs.valid_pullbackAlong hin
      ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)) hVS2
      (chartFiber A hv L f hv')
      (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)
        ≫ ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).structMap)
      (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      hsm2 hqc rfl
  have hVQ1 : (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
        (coverComparison A hv L f))).Valid := by
    rw [hT]
    exact hVQ2
  have hVb : ((MaxContactStep.coverTriple (A.baseChange L f) hv').withBoundary
      [MaxContactStep.coverContact (A.baseChange L f) hv']).Valid :=
    valid_withBoundary_singleton (MaxContactStep.coverTriple (A.baseChange L f) hv')
      hVC1 (MaxContactStep.coverContact (A.baseChange L f) hv')
      (MaxContactStepTwo.orderReduction_lemma11 hstar P (A.baseChange L f) hHyp')
  have hVQb := @OrderRed.CorrectnessInputs.valid_pullbackAlong hin
    ((MaxContactStep.coverTriple (A.baseChange L f) hv').withBoundary
      [MaxContactStep.coverContact (A.baseChange L f) hv']) hVb
    (chartFiber A hv L f hv')
    (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)
      ≫ (MaxContactStep.coverTriple (A.baseChange L f) hv').structMap)
    (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
    hsm1 hVQ1.quasiCompact rfl
  have hsncQ1 : CoordinatesDef2
      (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))).structMap
      [(MaxContactStep.coverContact (A.baseChange L f) hv').comap
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))] := hVQb.snc
  have hloftQ1 : AlgebraicGeometry.LocallyOfFiniteType
      (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))).structMap := hVQ1.locallyOfFiniteType
  have hadmQ1 : IsAdmissibleHypersurface
      (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))).base
      (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))).structMap
      (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))).ideal
      (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))).mult
      ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
          (coverComparison A hv L f))) :=
    @hAdm (MaxContactStep.coverTriple (A.baseChange L f) hv').base inferInstance hVC1.charZero
      (MaxContactStep.coverTriple (A.baseChange L f) hv').scheme
      (MaxContactStep.coverTriple (A.baseChange L f) hv').structMap hVC1.smooth
      hVC1.locallyOfFiniteType (chartFiber A hv L f hv')
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      hsm1 hVQ1.locallyOfFiniteType
      (MaxContactStep.coverTriple (A.baseChange L f) hv').ideal
      (MaxContactStep.coverTriple (A.baseChange L f) hv').mult hVC1.one_le_mult
      (MaxContactStep.coverContact (A.baseChange L f) hv')
      (MaxContactStepTwo.isAdmissibleHypersurface_coverContact hstar P (A.baseChange L f) hHyp')
  have hadmQ2 := MaxContactFunctor.isAdmissibleHypersurface_of_eq_triple hT.symm
    hVQ2.locallyOfFiniteType hVQ1.locallyOfFiniteType
    ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)))
    ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)))
    HEq.rfl hadmQ1
  have hsncQ2 := MaxContactFunctor.orderReduction_lemma13 hT.symm
    [(MaxContactStep.coverContact (A.baseChange L f) hv').comap
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))]
    [(MaxContactStep.coverContact (A.baseChange L f) hv').comap
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))]
    HEq.rfl hsncQ1
  have hO2 : ∀ x : ↥((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).scheme,
      orderAt ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)).ideal x
        ≤ ((((MaxContactStep.coverTriple A hv).baseChange L
            (coverBaseHom A hv L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [hbcO (MaxContactStep.coverTriple A hv) L (coverBaseHom A hv L f) hVCA x]
    exact MaxContactStepTwo.orderAt_coverTriple_ideal_le hstar P A hHyp _
  have hadmS2 := hbcA (MaxContactStep.coverTriple A hv) L (coverBaseHom A hv L f) hVCA hVS2
    (MaxContactStep.coverContact A hv)
    (MaxContactStepTwo.isAdmissibleHypersurface_coverContact hstar P A hHyp)
    (MaxContactStepTwo.orderReduction_lemma11 hstar P A hHyp)
  have hX : IsStrictPullbackSeq
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      (MaxContactBody.stepTwo hinv (A.baseChange L f) (fun S' _ i => Fam i S')
        (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
          (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))
        ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
          (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))).toMarkedSeq.toBlowupSeq
      (MaxContactStep.coverSeq (A.baseChange L f) hv' hinv
        (MaxContactFunctor.lowerFamily Fam (A.baseChange L f))).toSeq :=
    @StepTwoBaseChange₂.isStrictPullbackSeq_stepTwo hstar hin hMC hAdm hinv P hmono Fam B hspec
      (A.baseChange L f) hHyp'.dim_prop
      (MaxContactStep.coverTriple (A.baseChange L f) hv') hVC1
      (MaxContactStepTwo.orderAt_coverTriple_ideal_le hstar P (A.baseChange L f) hHyp')
      (StarCover.coverTriple_dim_le (A.baseChange L f) hv')
      (MaxContactStep.coverContact (A.baseChange L f) hv')
      (MaxContactStepTwo.isAdmissibleHypersurface_coverContact hstar P (A.baseChange L f) hHyp')
      (MaxContactStepTwo.orderReduction_lemma11 hstar P (A.baseChange L f) hHyp')
      (chartFiber A hv L f hv')
      (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      hsm1 hfl1 hsu1 hVQ1 hQdim
      ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)))
      hadmQ1 hsncQ1
  have hY0 : IsStrictPullbackSeq
      (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      (MaxContactBody.stepTwo hinv (A.baseChange L f) (fun S' _ i => Fam i S')
        (CallStep.pbTriple ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f))
          (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))
        ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
          (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))).toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv (A.baseChange L f) (fun S' _ i => Fam i S')
        ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f))
        ((MaxContactStep.coverContact A hv).comap
          (pullback.fst (MaxContactStep.coverTriple A hv).structMap
            (specMapField (MaxContactStep.coverTriple A hv).base L
              (coverBaseHom A hv L f))))).toMarkedSeq.toBlowupSeq :=
    @StepTwoBaseChange₂.isStrictPullbackSeq_stepTwo hstar hin hMC hAdm hinv P hmono Fam B hspec
      (A.baseChange L f) hHyp'.dim_prop
      ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f)) hVS2 hO2 hdimChart
      ((MaxContactStep.coverContact A hv).comap
        (pullback.fst (MaxContactStep.coverTriple A hv).structMap
          (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f))))
      hadmS2.1 hadmS2.2
      (chartFiber A hv L f hv')
      (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
      hsm2 hfl2 hsu2 hVQ2 hQdim
      ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)))
      hadmQ2 hsncQ2
  have hEqSeq : (MaxContactBody.stepTwo hinv (A.baseChange L f) (fun S' _ i => Fam i S')
        (CallStep.pbTriple ((MaxContactStep.coverTriple A hv).baseChange L (coverBaseHom A hv L f))
          (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))
        ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
          (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))).toMarkedSeq.toBlowupSeq
      = (MaxContactBody.stepTwo hinv (A.baseChange L f) (fun S' _ i => Fam i S')
        (CallStep.pbTriple (MaxContactStep.coverTriple (A.baseChange L f) hv')
          (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))
        ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
          (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv')
            (coverComparison A hv L f)))).toMarkedSeq.toBlowupSeq :=
    eq_of_heq (MaxContactFunctor.stepTwo_toBlowupSeq_heq hinv (A.baseChange L f)
      (fun S' _ i => Fam i S') hT.symm
      ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)))
      ((MaxContactStep.coverContact (A.baseChange L f) hv').comap
        (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f)))
      HEq.rfl)
  have hY := hY0.congr_upper hEqSeq
  have hZ := isStrictPullbackSeq_chart_baseChange hderiv hstar hinv P hmono Fam B hspec hinherit
    hbcV hbcO hbcA A hv L f hfpA hHyp hHyp' hdimChart
  exact isStrictPullbackSeq_descend_of_cover (pullback.fst A.structMap (specMapField A.base L f))
    (MaxContactStep.coverMap A hv) (MaxContactStep.coverMap (A.baseChange L f) hv')
    (coverComparison A hv L f)
    (pullback.fst (MaxContactStep.coverTriple A hv).structMap
      (specMapField (MaxContactStep.coverTriple A hv).base L (coverBaseHom A hv L f)))
    (pullback.fst (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
    (pullback.snd (MaxContactStep.coverMap (A.baseChange L f) hv') (coverComparison A hv L f))
    hfA hfl1 hfg' hsu1 hsg' pullback.condition hsqc.w.symm
    _ _ _ _ _ _ hX hY hZ hd hd'

private theorem transport_isStrictPullbackSeq_of_eq_triple
    (hinv : IsoInvariance.{u}) (Fam : ℕ → Principalization.{u})
    {T₁ T₂ : MarkedTriple.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.Valid) (hv₂ : T₂.Valid) (d : BlowupData T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : BlowupSeq Z)
    (hcrit : ∀ e : BlowupData T₂.scheme,
      IsStrictPullbackSeq (MaxContactStep.coverMap T₂ hv₂)
          (MaxContactStep.coverSeq T₂ hv₂ hinv
            (MaxContactFunctor.lowerFamily Fam T₂)).toSeq e.toSeq →
        IsStrictPullbackSeq ψ' e.toSeq w)
    (hd : IsStrictPullbackSeq (MaxContactStep.coverMap T₁ hv₁)
      (MaxContactStep.coverSeq T₁ hv₁ hinv
        (MaxContactFunctor.lowerFamily Fam T₁)).toSeq d.toSeq) :
    IsStrictPullbackSeq ψ d.toSeq w := by
  subst hT
  have hψ2 : ψ = ψ' := eq_of_heq hψ
  subst hψ2
  exact hcrit d hd

theorem mainFunctor_baseChange_strictPullback
    (hstar : _root_.Hironaka.StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u})
    (hMC : StepTwoBaseChange₂.TunedMaxContactInvariant.{u}) (hAdm : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hderiv : IsDerivBaseChange.{u})
    (hbcV : BaseChangeValid.{u}) (hbcO : BaseChangeOrder.{u}) (hbcA : BaseChangeAdmissible.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Fam : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (Fam j) B)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hsf : MaxContactFunctor.StarFacts hinv P Fam)
    (hmd : MaxContactFunctor.MarkingDescends hinv P Fam)
    (hcff : MaxContactFunctor.CoverFaithfullyFlat.{u} P)
    (htv : MaxContactFunctor.TrimValid.{u})
    (htm : MaxContactFunctor.TrimMarkingStable.{u})
    (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.structMap (specMapField T.base L f))]
    (E' : List (T.baseChange L f).scheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E')
    (hV' : ((T.baseChange L f).withBoundary E').Valid)
    (hP' : P ((T.baseChange L f).withBoundary E').dim)
    (hdimChart :
      ((MaxContactStep.coverTriple (MaxContactBody.trim T) (htv T hV)).baseChange L
          (coverBaseHom (MaxContactBody.trim T) (htv T hV) L (trimBaseHom T L f))).dim
        ≤ (T.baseChange L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (MaxContactStep.coverMap ((MaxContactBody.trim T).baseChange L (trimBaseHom T L f))
            (hbcV (MaxContactBody.trim T) L (trimBaseHom T L f) (htv T hV)))
          (coverComparison (MaxContactBody.trim T) (htv T hV) L (trimBaseHom T L f))
        ≫ ((MaxContactStep.coverTriple (MaxContactBody.trim T) (htv T hV)).baseChange L
            (coverBaseHom (MaxContactBody.trim T) (htv T hV) L (trimBaseHom T L f))).structMap))
    (hQdim : schemeDim
        (chartFiber (MaxContactBody.trim T) (htv T hV) L (trimBaseHom T L f)
          (hbcV (MaxContactBody.trim T) L (trimBaseHom T L f) (htv T hV)))
      ≤ (T.baseChange L f).dim) :
    IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (MaxContactFunctor.mainFunctor hinv Fam ((T.baseChange L f).withBoundary E')).toBlowupSeq
      (MaxContactFunctor.mainFunctor hinv Fam T).toBlowupSeq := by
  have hord : ∀ y : ↥(T.baseChange L f).scheme,
      orderAt (T.baseChange L f).ideal y
        = orderAt T.ideal ((pullback.fst T.structMap (specMapField T.base L f)) y) :=
    hbcO T L f hV
  have hord' : ∀ x : ↥((T.baseChange L f).withBoundary E').scheme,
      orderAt ((T.baseChange L f).withBoundary E').ideal x
        ≤ ((((T.baseChange L f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (hord x).le.trans (hO _)
  by_cases hemp : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (MaxContactFunctor.mainFunctor hinv Fam T).length = 0 :=
      MaxContactFunctor.mainFunctor_length_eq_zero hinv P Fam T hV hP hO hemp
    have hemp' : coSupport ((T.baseChange L f).withBoundary E').ideal
        ((T.baseChange L f).withBoundary E').mult = ∅ :=
      coSupport_baseChange_eq_empty T L f hord hemp
    have h2 : (MaxContactFunctor.mainFunctor hinv Fam
        ((T.baseChange L f).withBoundary E')).length = 0 :=
      MaxContactFunctor.mainFunctor_length_eq_zero hinv P Fam
        ((T.baseChange L f).withBoundary E') hV' hP' hord' hemp'
    exact IsStrictPullbackSeq.of_length_zero
      (pullback.fst T.structMap (specMapField T.base L f))
      (MaxContactFunctor.mainFunctor hinv Fam ((T.baseChange L f).withBoundary E')).toBlowupSeq
      (MaxContactFunctor.mainFunctor hinv Fam T).toBlowupSeq h2 h1
  · have hHypothesisAtTeichmuellerMaps : MaxContactFunctor.Hyp P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have hHypT' : MaxContactFunctor.Hyp P ((T.baseChange L f).withBoundary E') := by
      have hsurjfst := surjective_baseChange_fst T L f
      refine ⟨hP', hord', ?_, hV'⟩
      by_contra hcon
      exact hemp (coSupport_eq_empty_of_comap_eq_empty
        (pullback.fst T.structMap (specMapField T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, hmain⟩ :=
      MaxContactFunctor.exists_blowupData_coverSeq_trim hsf hmd htv htm T hHypothesisAtTeichmuellerMaps
    obtain ⟨d', hd', hmain'⟩ :=
      MaxContactFunctor.exists_blowupData_coverSeq_trim hsf hmd htv htm
        ((T.baseChange L f).withBoundary E') hHypT'
    rw [hmain, hmain']
    have hT : MaxContactBody.trim ((T.baseChange L f).withBoundary E')
        = (MaxContactBody.trim T).baseChange L (trimBaseHom T L f) :=
      trim_withBoundary_baseChange T L f E' hE
    have hflat : AlgebraicGeometry.Flat
        (pullback.fst (MaxContactBody.trim T).structMap
          (specMapField (MaxContactBody.trim T).base L (trimBaseHom T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.structMap (specMapField T.base L f)))
    have hHypBC : MaxContactFunctor.Hyp P
        ((MaxContactBody.trim T).baseChange L (trimBaseHom T L f)) := by
      rw [← hT]
      exact hHypT'.trimValid htv
    refine transport_isStrictPullbackSeq_of_eq_triple hinv Fam hT ((hHypT'.trimValid htv).valid)
      (hbcV (MaxContactBody.trim T) L (trimBaseHom T L f) (htv T hV)) d'
      (pullback.fst T.structMap (specMapField T.base L f))
      (pullback.fst T.structMap (specMapField T.base L f)) HEq.rfl d.toSeq ?_ hd'
    intro e he
    exact isStrictPullbackSeq_coverSeq_baseChange hstar hin hMC hAdm hderiv hbcV hbcO hbcA hinv P
      hmono Fam B hspec hinherit hcff (MaxContactBody.trim T) (htv T hV) L (trimBaseHom T L f)
      (hbcV (MaxContactBody.trim T) L (trimBaseHom T L f) (htv T hV))
      (hHypothesisAtTeichmuellerMaps.trimValid htv) hHypBC hdimChart hqc hQdim d e hd he

theorem mainFunctor_baseChange_strictPullback_of_descentFacts
    (hstar : _root_.Hironaka.StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u})
    (hMC : StepTwoBaseChange₂.TunedMaxContactInvariant.{u}) (hAdm : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hderiv : IsDerivBaseChange.{u})
    (hbcV : BaseChangeValid.{u}) (hbcO : BaseChangeOrder.{u}) (hbcA : BaseChangeAdmissible.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Fam : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (Fam j) B)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hsf : MaxContactFunctor.StarFacts hinv P Fam)
    (hdf : MaxContactFunctor.DescentFacts hinv P Fam B)
    (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.structMap (specMapField T.base L f))]
    (E' : List (T.baseChange L f).scheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E')
    (hV' : ((T.baseChange L f).withBoundary E').Valid)
    (hP' : P ((T.baseChange L f).withBoundary E').dim)
    (hdimChart :
      ((MaxContactStep.coverTriple (MaxContactBody.trim T)
            (MaxContactFunctor.trimValid_of_descentFacts hdf T hV)).baseChange L
          (coverBaseHom (MaxContactBody.trim T)
            (MaxContactFunctor.trimValid_of_descentFacts hdf T hV) L (trimBaseHom T L f))).dim
        ≤ (T.baseChange L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (MaxContactStep.coverMap ((MaxContactBody.trim T).baseChange L (trimBaseHom T L f))
            (hbcV (MaxContactBody.trim T) L (trimBaseHom T L f)
              (MaxContactFunctor.trimValid_of_descentFacts hdf T hV)))
          (coverComparison (MaxContactBody.trim T)
            (MaxContactFunctor.trimValid_of_descentFacts hdf T hV) L (trimBaseHom T L f))
        ≫ ((MaxContactStep.coverTriple (MaxContactBody.trim T)
              (MaxContactFunctor.trimValid_of_descentFacts hdf T hV)).baseChange L
            (coverBaseHom (MaxContactBody.trim T)
              (MaxContactFunctor.trimValid_of_descentFacts hdf T hV) L
              (trimBaseHom T L f))).structMap))
    (hQdim : schemeDim
        (chartFiber (MaxContactBody.trim T)
          (MaxContactFunctor.trimValid_of_descentFacts hdf T hV) L (trimBaseHom T L f)
          (hbcV (MaxContactBody.trim T) L (trimBaseHom T L f)
            (MaxContactFunctor.trimValid_of_descentFacts hdf T hV)))
      ≤ (T.baseChange L f).dim) :
    IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (MaxContactFunctor.mainFunctor hinv Fam ((T.baseChange L f).withBoundary E')).toBlowupSeq
      (MaxContactFunctor.mainFunctor hinv Fam T).toBlowupSeq := by
  exact mainFunctor_baseChange_strictPullback hstar hin hMC hAdm hderiv hbcV hbcO hbcA hinv P hmono
    Fam B hspec hinherit hsf (MaxContactFunctor.markingDescends_of_descentFacts hdf)
    (MaxContactFunctor.coverFaithfullyFlat_of_descentFacts hdf)
    (MaxContactFunctor.trimValid_of_descentFacts hdf)
    (MaxContactFunctor.trimMarkingStable_of_descentFacts hdf)
    T hV hP hO L f E' hE hV' hP' hdimChart hqc hQdim

end AdmissibleFieldBaseChange₂

end Hironaka

end
