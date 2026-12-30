import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothBaseChangeSNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentSeq
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.PruneRel
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackSeqEquiv
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallStrictPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectA
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.PullbackDeletion
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.SmoothBaseChangeDescent
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem isPullbackSeq_of_length_zero_both {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : BlowupSeq X') (s : BlowupSeq X) (ht : t.length = 0) (hs : s.length = 0) :
    IsPullbackSeq φ t s := by
  refine isPullbackSeq_of_length_zero_of_centers_invisible φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace MaxContactFunctor

def deleteUnits {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem deleteUnits_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    deleteUnits ((⊤ : X.IdealSheafData) :: L) = deleteUnits L := by
  simp [deleteUnits]

private theorem deleteUnits_cons_of_ne_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    deleteUnits (D :: L) = D :: deleteUnits L := by
  simp [deleteUnits, hD]

theorem deleteUnits_map_comap {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    deleteUnits (List.map (fun D => D.comap f) (deleteUnits L)) =
      deleteUnits (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [deleteUnits_cons_top, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [deleteUnits_cons_top]
    · rw [deleteUnits_cons_of_ne_top hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', deleteUnits_cons_top, deleteUnits_cons_top, ih]
      · rw [deleteUnits_cons_of_ne_top hD', deleteUnits_cons_of_ne_top hD', ih]

noncomputable abbrev deletionTriple (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    MarkedTriple.{u} :=
  (S.pullbackAlong X' (q ≫ S.structMap) q).withBoundary
    (deleteUnits (S.pullbackAlong X' (q ≫ S.structMap) q).boundary)

def StepTwoDeletion (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) : Prop :=
  ∀ (_hstar : _root_.Hironaka.StarFacts.{u}) (_hin : OrderRed.CorrectnessInputs.{u})
    (_hMC : StepTwoBaseChange₂.TunedMaxContactInvariant.{u})
    (_hAdm : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : Principalization.{u}, (∀ j : ℕ, IsDivisorRedSpec P j (A j) B) →
      IsDivisorShiftSpec P A →
      ∀ T T' : MarkedTriple.{u}, P T.dim → P T'.dim →
        ∀ S : MarkedTriple.{u}, S.Valid →
          (∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structMap],
                IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H) →
            CoordinatesDef2 S.structMap [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (deletionTriple S q).Valid →
              (deletionTriple S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (deletionTriple S q).structMap],
                  IsAdmissibleHypersurface (deletionTriple S q).base
                    (deletionTriple S q).structMap (deletionTriple S q).ideal
                    (deletionTriple S q).mult (H.comap q)) →
              CoordinatesDef2 (deletionTriple S q).structMap [H.comap q] →
              IsPullbackSeq q
                (MaxContactBody.stepTwo hinv T' (lowerFamily A T') (deletionTriple S q)
                  (H.comap q)).toMarkedSeq.toBlowupSeq
                (MaxContactBody.stepTwo hinv T (lowerFamily A T) S H).toMarkedSeq.toBlowupSeq

def VanishingOnEmpty (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) : Prop :=
  ∀ T : MarkedTriple.{u}, Hyp P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : BlowupSeq Y),
      t.length = 0 →
      coSupport (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      IsPullbackSeq g t (mainFunctor hinv A T).toBlowupSeq

noncomputable abbrev trimPullbackTriple (T : MarkedTriple.{u}) {Y : Scheme.{u}}
    (qY : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : MarkedTriple.{u} :=
  ((MaxContactBody.trim T).pullbackAlong Y qY h).withBoundary (deleteUnits E')

theorem stepTwo_blowupSeq_equiv_of_isAdmissibleHypersurface
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (_hshift : IsDivisorShiftSpec P A)
    (hstar0 : _root_.Hironaka.StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u})
    (hMC : StepTwoBaseChange₂.TunedMaxContactInvariant.{u})
    (hAdm : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (T : MarkedTriple.{u}) (hP : P T.dim)
    (S : MarkedTriple.{u}) (hv : S.Valid)
    (hord : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H])
    (hH' : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H')
    (hH'snc : CoordinatesDef2 S.structMap [H']) :
    (MaxContactBody.stepTwo hinv T (lowerFamily A T) S H).toMarkedSeq.toBlowupSeq.Equiv
      (MaxContactBody.stepTwo hinv T (lowerFamily A T) S H').toMarkedSeq.toBlowupSeq := by
  have hsmid : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have hflid : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have hsuid : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have hft2 : AlgebraicGeometry.LocallyOfFiniteType S.structMap := hv.locallyOfFiniteType
  have hpb : CallStep.pbTriple S (𝟙 S.scheme) = S := by
    simp [CallStep.pbTriple, MarkedTriple.pullbackAlong]
  have hVpb : (CallStep.pbTriple S (𝟙 S.scheme)).Valid := by rw [hpb]; exact hv
  have hdimpb : (CallStep.pbTriple S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have hHup : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (CallStep.pbTriple S (𝟙 S.scheme)).structMap],
      IsAdmissibleHypersurface (CallStep.pbTriple S (𝟙 S.scheme)).base
        (CallStep.pbTriple S (𝟙 S.scheme)).structMap
        (CallStep.pbTriple S (𝟙 S.scheme)).ideal
        (CallStep.pbTriple S (𝟙 S.scheme)).mult H := by
    intro inst
    exact isAdmissibleHypersurface_of_eq_triple hpb inst hft2 H H HEq.rfl (@hH hft2)
  have hHupsnc : CoordinatesDef2 (CallStep.pbTriple S (𝟙 S.scheme)).structMap [H] :=
    orderReduction_lemma13 hpb [H] [H] HEq.rfl hHsnc
  have hA := StepTwoBaseChange₂.isStrictPullbackSeq_stepTwo hstar0 hin hMC hAdm hinv P hmono A B hspec
    T hP S hv hord hdim H hH hHsnc (𝟙 S.scheme) hVpb hdimpb H hHup hHupsnc
  have hB := StepTwoBaseChange₂.isStrictPullbackSeq_stepTwo hstar0 hin hMC hAdm hinv P hmono A B hspec
    T hP S hv hord hdim H' hH' hH'snc (𝟙 S.scheme) hVpb hdimpb H hHup hHupsnc
  exact hA.descend hB (BlowupSeq.equiv_refl _)

private theorem map_comap_map_comap {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem trim_boundary_eq_deleteUnits (T : MarkedTriple.{u}) :
    (MaxContactBody.trim T).boundary = deleteUnits T.boundary := by
  rw [MaxContactBody.trim_boundary]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem deleteUnits_eq_of_boundaryEquiv {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : MarkedTriple.BoundaryEquiv L L') : deleteUnits L = deleteUnits L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : deleteUnits L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = deleteUnits L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem deleteUnits_map_comap_congr {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : deleteUnits L = deleteUnits L') :
    deleteUnits (List.map (fun D => D.comap g) L)
      = deleteUnits (List.map (fun D => D.comap g) L') := by
  rw [← deleteUnits_map_comap g L, ← deleteUnits_map_comap g L', hL]

private theorem markedTriple_mk_congr {k : Type u} [fk : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := fk, scheme := Z, structMap := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : MarkedTriple.{u}) =
      { base := k, instField := fk, scheme := Z, structMap := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem deletionTriple_coverTriple_eq (T : MarkedTriple.{u}) {Y : Scheme.{u}}
    (qY : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structMap = qY)
    (E' : List Y.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y qY h).boundary E')
    (htrimv : (MaxContactBody.trim T).Valid)
    (hpbv : (trimPullbackTriple T qY h E').Valid)
    [AlgebraicGeometry.Surjective (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv ≫ h)
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))] :
    deletionTriple (MaxContactStep.coverTriple (trimPullbackTriple T qY h E') hpbv)
        (Limits.pullback.fst
          (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)) =
      deletionTriple (MaxContactStep.coverTriple (MaxContactBody.trim T) htrimv)
        (Limits.pullback.snd
          (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)) := by
  subst hq
  have hcond :
      Limits.pullback.fst
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
        (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
      = Limits.pullback.snd
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
        MaxContactStep.coverMap (MaxContactBody.trim T) htrimv := Limits.pullback.condition
  have hcond2 :
      (Limits.pullback.fst
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
        MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv) ≫ h
      = Limits.pullback.snd
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
        MaxContactStep.coverMap (MaxContactBody.trim T) htrimv :=
    (Category.assoc _ _ _).trans hcond
  have hti : MaxContactStep.tunedIdeal (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv
      = (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv).comap h := by
    have : AlgebraicGeometry.Smooth T.structMap := htrimv.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := htrimv.locallyOfFiniteType
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.structMap) := hpbv.locallyOfFiniteType
    exact tuned_comap T.base T.structMap h T.ideal T.mult
  have hsmC := congrArg (fun φ => φ ≫ T.structMap) hcond2
  have hsm :
      Limits.pullback.fst
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
        (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫
          (h ≫ T.structMap))
      = Limits.pullback.snd
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv ≫ T.structMap) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (hsmC.trans (Category.assoc _ _ _)))
  have i1 := congrArg (fun J => (J.comap
      (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv)).comap
      (Limits.pullback.fst
        (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))) hti
  have i2 :
      (((MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv).comap h).comap
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv)).comap
        (Limits.pullback.fst
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
      = (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv).comap
        (Limits.pullback.fst
            (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)))
      (Scheme.IdealSheafData.comap_comp
        (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv)
        (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv) _ _).symm
  have i3 := congrArg
      (fun φ => (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv).comap φ) hcond
  have i4 :
      (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv).comap
          (Limits.pullback.snd
              (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
              (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
            MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)
      = ((MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv).comap
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)).comap
        (Limits.pullback.snd
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)) :=
    Scheme.IdealSheafData.comap_comp
      (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv) _ _
  have hideal :
      ((MaxContactStep.tunedIdeal (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv).comap
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv)).comap
        (Limits.pullback.fst
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
      = ((MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrimv).comap
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)).comap
        (Limits.pullback.snd
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)) :=
    i1.trans (i2.trans (i3.trans i4))
  have hE'' : deleteUnits E' = deleteUnits (List.map (fun D => D.comap h) T.boundary) :=
    (deleteUnits_eq_of_boundaryEquiv hE).symm
  have b1 :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv))
          (deleteUnits E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
              (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
            MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv))
          (deleteUnits E') := map_comap_map_comap _ _ _
  have hb :
      deleteUnits (List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv))
          (deleteUnits E')))
      = deleteUnits (List.map (fun D => D.comap
          (Limits.pullback.snd
            (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
          (MaxContactBody.trim T).boundary)) :=
    calc deleteUnits (List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv))
          (deleteUnits E')))
        = deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv))
            (deleteUnits E')) := congrArg deleteUnits b1
      _ = deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv))
            E') := deleteUnits_map_comap _ _
      _ = deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv))
            (List.map (fun D => D.comap h) T.boundary)) := deleteUnits_map_comap_congr _ hE''
      _ = deleteUnits (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv) ≫ h))
            T.boundary) := congrArg deleteUnits (map_comap_map_comap _ h _)
      _ = deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
            T.boundary) :=
          congrArg (fun φ => deleteUnits (List.map (fun D => D.comap φ) T.boundary)) hcond2
      _ = deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
            (deleteUnits T.boundary)) := (deleteUnits_map_comap _ _).symm
      _ = deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
            (MaxContactBody.trim T).boundary) :=
          congrArg (fun L => deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
              MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)) L))
            (trim_boundary_eq_deleteUnits T).symm
      _ = deleteUnits (List.map (fun D => D.comap
            (Limits.pullback.snd
              (MaxContactStep.coverMap (trimPullbackTriple T (h ≫ T.structMap) h E') hpbv ≫ h)
              (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)))
          (List.map (fun D => D.comap
            (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
            (MaxContactBody.trim T).boundary)) :=
          congrArg deleteUnits (map_comap_map_comap _ _ _).symm
  exact markedTriple_mk_congr hsm hideal rfl hb

private theorem filter_eq_deleteUnits {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = deleteUnits L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun hne => hne rfl)
      rw [deleteUnits_cons_top]
      simp [hpf, ih]
    · have hpt : p D = true := (hp D).2 hD
      rw [deleteUnits_cons_of_ne_top hD]
      simp [hpt, ih]

private theorem trim_eq_withBoundary_deleteUnits (S : MarkedTriple.{u}) :
    MaxContactBody.trim S = S.withBoundary (deleteUnits S.boundary) := by
  rw [MaxContactBody.trim_def]
  exact congrArg S.withBoundary
    (filter_eq_deleteUnits _ (fun D => by simp) S.boundary)

private theorem ne_top_of_mem_deleteUnits {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ deleteUnits L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [deleteUnits] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [deleteUnits_cons_top] at hD
      exact ih D hD
    · rw [deleteUnits_cons_of_ne_top hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem isStrictPullbackSeq_coverSeq_of_eq (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u}) {S₁ S₂ : MarkedTriple.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.Valid) (hv₂ : S₂.Valid) (e₁ : BlowupData S₁.scheme) (e₂ : BlowupData S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : IsStrictPullbackSeq (MaxContactStep.coverMap S₁ hv₁)
        (MaxContactStep.coverSeq S₁ hv₁ hinv (lowerFamily A S₁)).toSeq e₁.toSeq) :
    IsStrictPullbackSeq (MaxContactStep.coverMap S₂ hv₂)
        (MaxContactStep.coverSeq S₂ hv₂ hinv (lowerFamily A S₂)).toSeq e₂.toSeq := by
  subst hS
  cases hee
  exact hd

private theorem hyp_of_eq {P : ℕ → Prop} {S₁ S₂ : MarkedTriple.{u}}
    (hS : S₁ = S₂) (hy : Hyp P S₁) : Hyp P S₂ := by
  subst hS
  exact hy

private theorem isPullbackSeq_of_coverDescent {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : BlowupSeq C₁) (t₂ : BlowupSeq C₂) (s₁ : BlowupSeq X) (s₂ : BlowupSeq Y)
    (hd₁ : IsStrictPullbackSeq c₁ t₁ s₁) (hd₂ : IsStrictPullbackSeq c₂ t₂ s₂)
    (hne₂ : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : BlowupSeq (Limits.pullback (c₂ ≫ h) c₁),
      IsStrictPullbackSeq (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      IsStrictPullbackSeq (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.prune.Equiv v'.prune) :
    IsPullbackSeq h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have hflfst : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hsufst : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : IsStrictPullbackSeq h (s₁.baseChangeSeq h) s₁ :=
    isStrictPullbackSeq_baseChangeSeq s₁ h
  refine (IsStrictPullbackSeq.prune_isPullbackSeq hw).of_equiv ?_
  have hu : IsStrictPullbackSeq (c₂ ≫ h) (s₁.baseChangeSeq (c₂ ≫ h)) s₁ :=
    isStrictPullbackSeq_baseChangeSeq s₁ (c₂ ≫ h)
  have hu' : IsStrictPullbackSeq c₂ (s₁.baseChangeSeq (c₂ ≫ h)) (s₁.baseChangeSeq h) :=
    hu.cancelBaseChange
  have hv : IsStrictPullbackSeq (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.baseChangeSeq (c₂ ≫ h)).baseChangeSeq (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.baseChangeSeq (c₂ ≫ h)) := isStrictPullbackSeq_baseChangeSeq _ _
  have hv2 : IsStrictPullbackSeq (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.baseChangeSeq (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    isStrictPullbackSeq_baseChangeSeq _ _
  have hv1 : IsStrictPullbackSeq (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.baseChangeSeq (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    isStrictPullbackSeq_baseChangeSeq _ _
  have e1 : IsStrictPullbackSeq (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.baseChangeSeq (c₂ ≫ h)).baseChangeSeq (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (hv.comp hu).congr_hom Limits.pullback.condition
  have e2 : IsStrictPullbackSeq (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.baseChangeSeq (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have e3 : ((s₁.baseChangeSeq (c₂ ≫ h)).baseChangeSeq
      (Limits.pullback.fst (c₂ ≫ h) c₁)).Equiv
      (t₁.baseChangeSeq (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.unique e2
  have hmid : (s₁.baseChangeSeq (c₂ ≫ h)).prune.Equiv t₂.prune :=
    IsStrictPullbackSeq.descend hv.prune hv2.prune
      ((e3.prune).trans (hcomp _ _ hv2 hv1).symm)
  have hfin : (s₁.baseChangeSeq h).prune.Equiv s₂.prune :=
    IsStrictPullbackSeq.descend hu'.prune hd₂.prune hmid
  exact hfin.trans (BlowupSeq.prune_equiv_self s₂
    (fun i hi => hd₂.center_ne_top_of_center_ne_top hne₂ i hi))

private theorem smooth_and_surjective_pullback {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem deletionTriple_eq_trim (S : MarkedTriple.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    deletionTriple S q = MaxContactBody.trim (S.pullbackAlong X' (q ≫ S.structMap) q) :=
  (trim_eq_withBoundary_deleteUnits (S.pullbackAlong X' (q ≫ S.structMap) q)).symm

private theorem boundary_ne_top_of_eq {S₁ S₂ : MarkedTriple.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem coverTriple_boundary_ne_top (S : MarkedTriple.{u}) (hv : S.Valid)
    [AlgebraicGeometry.Surjective (MaxContactStep.coverMap S hv)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (MaxContactStep.coverTriple S hv).boundary, D ≠ ⊤ := by
  refine boundary_ne_top_of_eq (StarCover.coverTriple_eq_pullbackAlong S hv).symm ?_
  intro D hD
  have hD2 : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (MaxContactStep.coverMap S hv)) S.boundary := hD
  obtain ⟨D₀, hD₀, rfl⟩ := List.mem_map.1 hD2
  exact (comap_ne_top_iff_of_surjective (MaxContactStep.coverMap S hv) D₀).2 (hb D₀ hD₀)

private theorem orderAt_coverTriple_le (hstar0 : _root_.Hironaka.StarFacts.{u})
    (horder : TunedSheafOrderStatement.{u}) (S : MarkedTriple.{u}) (hv : S.Valid)
    (hord : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : MaxOrderEq S.ideal S.mult) :
    ∀ x : ↥(MaxContactStep.coverTriple S hv).scheme,
      orderAt (MaxContactStep.coverTriple S hv).ideal x
        ≤ ((MaxContactStep.coverTriple S hv).mult : ℕ∞) := by
  have hgood := MaxContactStep.isGoodCover_coverData S hv (hstar0.exists_goodCover S hv hord)
  have hcv : (MaxContactStep.coverTriple S hv).Valid :=
    hstar0.coverTriple_valid S hv hord hgood
  have hsm : AlgebraicGeometry.Smooth S.structMap := hv.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.structMap := hv.locallyOfFiniteType
  have hcz : CharZero S.base := hv.charZero
  have hnoe : IsNoetherianRing S.base := inferInstance
  have hsmc : AlgebraicGeometry.Smooth (MaxContactStep.coverMap S hv) :=
    MaxContactStep.smooth_coverMap_of_valid S hv
  have hs : 1 ≤ MaxContactStep.tuneMult S := hcv.one_le_mult
  have hOL : OrderLE (MaxContactStep.tunedIdeal S hv) (MaxContactStep.tuneMult S) :=
    horder.orderLE S.base S.scheme S.structMap S.ideal S.mult hv.one_le_mult hmax
      (MaxContactStep.tuneMult S) hs
  have hOL' : ∀ y : ↥S.scheme, orderAt (MaxContactStep.tunedIdeal S hv) y
      ≤ ((MaxContactStep.tuneMult S : ℕ) : ℕ∞) := hOL
  intro x
  show orderAt ((MaxContactStep.tunedIdeal S hv).comap (MaxContactStep.coverMap S hv)) x
      ≤ ((MaxContactStep.tuneMult S : ℕ) : ℕ∞)
  rw [orderAt_comap S.base S.structMap (MaxContactStep.coverMap S hv)
    (MaxContactStep.tunedIdeal S hv) x]
  exact hOL' _

private theorem prune_equiv_of_deletion
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (hshift : IsDivisorShiftSpec P A)
    (hstar0 : _root_.Hironaka.StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u})
    (hMC : StepTwoBaseChange₂.TunedMaxContactInvariant.{u})
    (hAdm : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hdel : StepTwoDeletion hinv P A) (htv : TrimValid.{u})
    (S₁ S₂ : MarkedTriple.{u}) (hv₁ : S₁.Valid) (hv₂ : S₂.Valid)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (hord₁ : ∀ x : ↥S₁.scheme, orderAt S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (hord₂ : ∀ x : ↥S₂.scheme, orderAt S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (_hcsn₁ : (coSupport S₁.ideal S₁.mult).Nonempty)
    (_hcsn₂ : (coSupport S₂.ideal S₂.mult).Nonempty)
    (hbd₁ : ∀ D ∈ S₁.boundary, D ≠ ⊤) (hbd₂ : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (hsuc₁ : AlgebraicGeometry.Surjective (MaxContactStep.coverMap S₁ hv₁))
    (hsuc₂ : AlgebraicGeometry.Surjective (MaxContactStep.coverMap S₂ hv₂))
    (hcord₁ : ∀ x : ↥(MaxContactStep.coverTriple S₁ hv₁).scheme,
      orderAt (MaxContactStep.coverTriple S₁ hv₁).ideal x
        ≤ ((MaxContactStep.coverTriple S₁ hv₁).mult : ℕ∞))
    (hcord₂ : ∀ x : ↥(MaxContactStep.coverTriple S₂ hv₂).scheme,
      orderAt (MaxContactStep.coverTriple S₂ hv₂).ideal x
        ≤ ((MaxContactStep.coverTriple S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (MaxContactStep.coverTriple S₁ hv₁).scheme)
    (π₂ : Q ⟶ (MaxContactStep.coverTriple S₂ hv₂).scheme)
    (hsmπ₁ : AlgebraicGeometry.Smooth π₁) (hsmπ₂ : AlgebraicGeometry.Smooth π₂)
    (hdeleq : deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂
      = deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (MaxContactStep.coverTriple S₁ hv₁).structMap))
    (hdim : (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : BlowupSeq Q)
    (hvv : IsStrictPullbackSeq π₂ v
      (MaxContactStep.coverSeq S₂ hv₂ hinv (lowerFamily A S₂)).toSeq)
    (hvv' : IsStrictPullbackSeq π₁ v'
      (MaxContactStep.coverSeq S₁ hv₁ hinv (lowerFamily A S₁)).toSeq) :
    v.prune.Equiv v'.prune := by
  have := hqc
  have := hsuc₁
  have := hsuc₂
  have := hsmπ₁
  have := hsmπ₂
  have hgood₁ := MaxContactStep.isGoodCover_coverData S₁ hv₁ (hstar0.exists_goodCover S₁ hv₁ hord₁)
  have hgood₂ := MaxContactStep.isGoodCover_coverData S₂ hv₂ (hstar0.exists_goodCover S₂ hv₂ hord₂)
  have hcv₁ : (MaxContactStep.coverTriple S₁ hv₁).Valid :=
    hstar0.coverTriple_valid S₁ hv₁ hord₁ hgood₁
  have hcv₂ : (MaxContactStep.coverTriple S₂ hv₂).Valid :=
    hstar0.coverTriple_valid S₂ hv₂ hord₂ hgood₂
  have : AlgebraicGeometry.Smooth (MaxContactStep.coverTriple S₁ hv₁).structMap := hcv₁.smooth
  have : AlgebraicGeometry.Smooth (MaxContactStep.coverTriple S₂ hv₂).structMap := hcv₂.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.coverTriple S₁ hv₁).structMap := hcv₁.locallyOfFiniteType
  have : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.coverTriple S₂ hv₂).structMap := hcv₂.locallyOfFiniteType
  have : CharZero (MaxContactStep.coverTriple S₁ hv₁).base := hcv₁.charZero
  have : CharZero (MaxContactStep.coverTriple S₂ hv₂).base := hcv₂.charZero
  have hm₁ : 1 ≤ (MaxContactStep.coverTriple S₁ hv₁).mult := hcv₁.one_le_mult
  have hm₂ : 1 ≤ (MaxContactStep.coverTriple S₂ hv₂).mult := hcv₂.one_le_mult
  have hcdim₁ : (MaxContactStep.coverTriple S₁ hv₁).dim ≤ S₁.dim :=
    hstar0.coverTriple_dim_le S₁ hv₁
  have hcdim₂ : (MaxContactStep.coverTriple S₂ hv₂).dim ≤ S₂.dim :=
    hstar0.coverTriple_dim_le S₂ hv₂
  have hcadm₁ : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.coverTriple S₁ hv₁).structMap],
      IsAdmissibleHypersurface (MaxContactStep.coverTriple S₁ hv₁).base
        (MaxContactStep.coverTriple S₁ hv₁).structMap
        (MaxContactStep.coverTriple S₁ hv₁).ideal
        (MaxContactStep.coverTriple S₁ hv₁).mult
        (MaxContactStep.coverContact S₁ hv₁) := by
    intro _inst
    exact hstar0.coverContact_admissible S₁ hv₁ hgood₁
  have hcadm₂ : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.coverTriple S₂ hv₂).structMap],
      IsAdmissibleHypersurface (MaxContactStep.coverTriple S₂ hv₂).base
        (MaxContactStep.coverTriple S₂ hv₂).structMap
        (MaxContactStep.coverTriple S₂ hv₂).ideal
        (MaxContactStep.coverTriple S₂ hv₂).mult
        (MaxContactStep.coverContact S₂ hv₂) := by
    intro _inst
    exact hstar0.coverContact_admissible S₂ hv₂ hgood₂
  have hcsnc₁ : CoordinatesDef2 (MaxContactStep.coverTriple S₁ hv₁).structMap
      [MaxContactStep.coverContact S₁ hv₁] := hstar0.orderReductionField3 S₁ hv₁ hgood₁
  have hcsnc₂ : CoordinatesDef2 (MaxContactStep.coverTriple S₂ hv₂).structMap
      [MaxContactStep.coverContact S₂ hv₂] := hstar0.orderReductionField3 S₂ hv₂ hgood₂
  have hcbd₁ : ∀ D ∈ (MaxContactStep.coverTriple S₁ hv₁).boundary, D ≠ ⊤ :=
    coverTriple_boundary_ne_top S₁ hv₁ hbd₁
  have hcbd₂ : ∀ D ∈ (MaxContactStep.coverTriple S₂ hv₂).boundary, D ≠ ⊤ :=
    coverTriple_boundary_ne_top S₂ hv₂ hbd₂
  have hpbv₁ : ((MaxContactStep.coverTriple S₁ hv₁).pullbackAlong Q
      (π₁ ≫ (MaxContactStep.coverTriple S₁ hv₁).structMap) π₁).Valid :=
    hin.valid_pullbackAlong (MaxContactStep.coverTriple S₁ hv₁) hcv₁ Q
      (π₁ ≫ (MaxContactStep.coverTriple S₁ hv₁).structMap) π₁ rfl
  have hdv₁ : (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).Valid := by
    rw [deletionTriple_eq_trim]
    exact htv _ hpbv₁
  have hdv₂ : (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).Valid := by
    rw [hdeleq]
    exact hdv₁
  have hdim₂ : (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [hdeleq]
    exact hdim
  have hdord₁ : ∀ x : ↥(deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).scheme,
      orderAt (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).ideal x
        ≤ ((deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => StepTwoBaseChange₂.orderAt_pbTriple_le (MaxContactStep.coverTriple S₁ hv₁) π₁ hcv₁ hcord₁ x
  have hdadm₁ : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).structMap],
      IsAdmissibleHypersurface (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).base
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).structMap
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).ideal
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).mult
        ((MaxContactStep.coverContact S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (MaxContactStep.coverTriple S₁ hv₁).structMap) := inst
    exact hAdm (MaxContactStep.coverTriple S₁ hv₁).base
      (MaxContactStep.coverTriple S₁ hv₁).scheme (MaxContactStep.coverTriple S₁ hv₁).structMap
      Q π₁ (MaxContactStep.coverTriple S₁ hv₁).ideal (MaxContactStep.coverTriple S₁ hv₁).mult
      hm₁ (MaxContactStep.coverContact S₁ hv₁) hcadm₁
  have hdadm₂ : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).structMap],
      IsAdmissibleHypersurface (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).base
        (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).structMap
        (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).ideal
        (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).mult
        ((MaxContactStep.coverContact S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (MaxContactStep.coverTriple S₂ hv₂).structMap) := inst
    exact hAdm (MaxContactStep.coverTriple S₂ hv₂).base
      (MaxContactStep.coverTriple S₂ hv₂).scheme (MaxContactStep.coverTriple S₂ hv₂).structMap
      Q π₂ (MaxContactStep.coverTriple S₂ hv₂).ideal (MaxContactStep.coverTriple S₂ hv₂).mult
      hm₂ (MaxContactStep.coverContact S₂ hv₂) hcadm₂
  have hdsnc₁ : CoordinatesDef2 (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).structMap
      [(MaxContactStep.coverContact S₁ hv₁).comap π₁] :=
    coordinates_lemma26 (MaxContactStep.coverTriple S₁ hv₁).structMap π₁
      (MaxContactStep.coverContact S₁ hv₁) hcsnc₁
  have hdsnc₂ : CoordinatesDef2 (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).structMap
      [(MaxContactStep.coverContact S₂ hv₂).comap π₂] :=
    coordinates_lemma26 (MaxContactStep.coverTriple S₂ hv₂).structMap π₂
      (MaxContactStep.coverContact S₂ hv₂) hcsnc₂
  have hA : IsPullbackSeq π₁
      (MaxContactBody.stepTwo hinv S₂ (lowerFamily A S₂)
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁)
        ((MaxContactStep.coverContact S₁ hv₁).comap π₁)).toMarkedSeq.toBlowupSeq
      (MaxContactStep.coverSeq S₁ hv₁ hinv (lowerFamily A S₁)).toSeq :=
    hdel hstar0 hin hMC hAdm hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (MaxContactStep.coverTriple S₁ hv₁) hcv₁ hcord₁ hcdim₁
      (MaxContactStep.coverContact S₁ hv₁) hcadm₁ hcsnc₁ hcbd₁ π₁ hdv₁ hdim hdadm₁ hdsnc₁
  have hB : IsPullbackSeq π₂
      (MaxContactBody.stepTwo hinv S₂ (lowerFamily A S₂)
        (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂)
        ((MaxContactStep.coverContact S₂ hv₂).comap π₂)).toMarkedSeq.toBlowupSeq
      (MaxContactStep.coverSeq S₂ hv₂ hinv (lowerFamily A S₂)).toSeq :=
    hdel hstar0 hin hMC hAdm hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (MaxContactStep.coverTriple S₂ hv₂) hcv₂ hcord₂ hcdim₂
      (MaxContactStep.coverContact S₂ hv₂) hcadm₂ hcsnc₂ hcbd₂ π₂ hdv₂ hdim₂ hdadm₂ hdsnc₂
  have hu : (MaxContactBody.stepTwo hinv S₂ (lowerFamily A S₂)
        (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂)
        ((MaxContactStep.coverContact S₂ hv₂).comap π₂)).toMarkedSeq.toBlowupSeq
      = (MaxContactBody.stepTwo hinv S₂ (lowerFamily A S₂)
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁)
        ((MaxContactStep.coverContact S₂ hv₂).comap π₂)).toMarkedSeq.toBlowupSeq :=
    eq_of_heq (stepTwo_toBlowupSeq_heq hinv S₂ (lowerFamily A S₂) hdeleq
      ((MaxContactStep.coverContact S₂ hv₂).comap π₂)
      ((MaxContactStep.coverContact S₂ hv₂).comap π₂) HEq.rfl)
  have hdsnc₂' : CoordinatesDef2 (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).structMap
      [(MaxContactStep.coverContact S₂ hv₂).comap π₂] :=
    orderReduction_lemma13 hdeleq.symm
      [(MaxContactStep.coverContact S₂ hv₂).comap π₂]
      [(MaxContactStep.coverContact S₂ hv₂).comap π₂] HEq.rfl hdsnc₂
  have hdadm₂' : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).structMap],
      IsAdmissibleHypersurface (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).base
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).structMap
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).ideal
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁).mult
        ((MaxContactStep.coverContact S₂ hv₂).comap π₂) := by
    intro inst
    have hft2 : AlgebraicGeometry.LocallyOfFiniteType
        (deletionTriple (MaxContactStep.coverTriple S₂ hv₂) π₂).structMap := by
      rw [hdeleq]
      exact inst
    exact isAdmissibleHypersurface_of_eq_triple hdeleq.symm inst hft2
      ((MaxContactStep.coverContact S₂ hv₂).comap π₂)
      ((MaxContactStep.coverContact S₂ hv₂).comap π₂) HEq.rfl (@hdadm₂ hft2)
  have hmid : (MaxContactBody.stepTwo hinv S₂ (lowerFamily A S₂)
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁)
        ((MaxContactStep.coverContact S₂ hv₂).comap π₂)).toMarkedSeq.toBlowupSeq.Equiv
      (MaxContactBody.stepTwo hinv S₂ (lowerFamily A S₂)
        (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁)
        ((MaxContactStep.coverContact S₁ hv₁).comap π₁)).toMarkedSeq.toBlowupSeq :=
    stepTwo_blowupSeq_equiv_of_isAdmissibleHypersurface hinv P hmono A B hspec hshift hstar0
      hin hMC hAdm
      S₂ hP₂ (deletionTriple (MaxContactStep.coverTriple S₁ hv₁) π₁) hdv₁ hdord₁ hdim
      ((MaxContactStep.coverContact S₂ hv₂).comap π₂)
      ((MaxContactStep.coverContact S₁ hv₁).comap π₁)
      hdadm₂' hdsnc₂' hdadm₁ hdsnc₁
  have e₂ := IsPullbackSeq.equiv hvv.prune_isPullbackSeq hB
  have e₁ := IsPullbackSeq.equiv hvv'.prune_isPullbackSeq hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem mainFunctor_isPullbackSeq_of_smooth_deletion
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (hshift : IsDivisorShiftSpec P A)
    (hstar0 : _root_.Hironaka.StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u})
    (hMC : StepTwoBaseChange₂.TunedMaxContactInvariant.{u})
    (hAdm : StepTwoBaseChange₂.SmoothAdmissiblePullback.{u})
    (hdel : StepTwoDeletion hinv P A) (hvan : VanishingOnEmpty hinv P A)
    (hsf : StarFacts hinv P A) (hmd : MarkingDescends hinv P A)
    (hff : CoverFaithfullyFlat.{u} P) (htv : TrimValid.{u}) (htm : TrimMarkingStable.{u})
    (T : MarkedTriple.{u}) (hv : T.Valid) (hP : P T.dim)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.structMap = qY)
    (E' : List Y.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.pullbackAlong Y qY h).boundary E')
    (hv' : ((T.pullbackAlong Y qY h).withBoundary E').Valid)
    (hP' : P ((T.pullbackAlong Y qY h).withBoundary E').dim)
    (htrimv : (MaxContactBody.trim T).Valid)
    (hpbv : (trimPullbackTriple T qY h E').Valid)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) ≫
        (MaxContactStep.coverTriple (MaxContactBody.trim T) htrimv).structMap))
    (hdimfp : schemeDim
        (Limits.pullback (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv ≫ h)
          (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)) ≤
      (T.pullbackAlong Y qY h).dim) :
    IsPullbackSeq h
      (mainFunctor hinv A ((T.pullbackAlong Y qY h).withBoundary E')).toBlowupSeq
      (mainFunctor hinv A T).toBlowupSeq := by
  have horder : TunedSheafOrderStatement.{u} :=
    hstar0.tuning.coSupport_tunedSheaf_eq_and_orderLE
  have hord₂ : ∀ x : ↥((T.pullbackAlong Y qY h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y qY h).withBoundary E').ideal x
        ≤ ((((T.pullbackAlong Y qY h).withBoundary E').mult : ℕ) : ℕ∞) :=
    fun x => StepTwoBaseChange₂.orderAt_pbTriple_le T h hv hord x
  by_cases hemp₂ : coSupport (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have hlen₂ :
        (mainFunctor hinv A ((T.pullbackAlong Y qY h).withBoundary E')).toBlowupSeq.length = 0 :=
      mainFunctor_length_eq_zero hinv P A _ hv' hP' hord₂ hemp₂
    by_cases hemp₁ : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact isPullbackSeq_of_length_zero_both h _ _ hlen₂
        (mainFunctor_length_eq_zero hinv P A T hv hP hord hemp₁)
    · exact hvan T ⟨hP, hord, Set.nonempty_iff_ne_empty.mpr hemp₁, hv⟩ h _ hlen₂ hemp₂
  · have hcs₂ : (coSupport (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hemp₂
    have hcs₁ : (coSupport T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hzero
      exact hemp₂ (coSupport_comap_eq_empty T hv h hzero)
    have hypT : Hyp P T := ⟨hP, hord, hcs₁, hv⟩
    have hypT₂ : Hyp P ((T.pullbackAlong Y qY h).withBoundary E') := ⟨hP', hord₂, hcs₂, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := exists_blowupData_coverSeq_trim hsf hmd htv htm T hypT
    obtain ⟨d₂, hd₂, he₂⟩ := exists_blowupData_coverSeq_trim hsf hmd htv htm
      ((T.pullbackAlong Y qY h).withBoundary E') hypT₂
    have htrim₂ : MaxContactBody.trim ((T.pullbackAlong Y qY h).withBoundary E')
        = trimPullbackTriple T qY h E' :=
      (trim_eq_withBoundary_deleteUnits ((T.pullbackAlong Y qY h).withBoundary E')).trans rfl
    have hypS₁ : Hyp P (MaxContactBody.trim T) := hypT.trimValid htv
    have hypS₂ : Hyp P (trimPullbackTriple T qY h E') :=
      hyp_of_eq htrim₂ (hypT₂.trimValid htv)
    have hd₁' : IsStrictPullbackSeq (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)
        (MaxContactStep.coverSeq (MaxContactBody.trim T) htrimv hinv
          (lowerFamily A (MaxContactBody.trim T))).toSeq d₁.toSeq := hd₁
    have hd₂' : IsStrictPullbackSeq (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv)
        (MaxContactStep.coverSeq (trimPullbackTriple T qY h E') hpbv hinv
          (lowerFamily A (trimPullbackTriple T qY h E'))).toSeq d₂.toSeq :=
      isStrictPullbackSeq_coverSeq_of_eq hinv A htrim₂ ((hypT₂.trimValid htv).valid) hpbv d₂ d₂
        HEq.rfl hd₂
    have hfl₁ : AlgebraicGeometry.Flat
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) :=
      (hff (MaxContactBody.trim T) hypS₁).2
    have hsu₁ : AlgebraicGeometry.Surjective
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) :=
      (hff (MaxContactBody.trim T) hypS₁).1
    have hfl₂ : AlgebraicGeometry.Flat
        (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv) :=
      (hff (trimPullbackTriple T qY h E') hypS₂).2
    have hsu₂ : AlgebraicGeometry.Surjective
        (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv) :=
      (hff (trimPullbackTriple T qY h E') hypS₂).1
    have hne₂ : ∀ i, i < (MaxContactStep.coverSeq (trimPullbackTriple T qY h E') hpbv hinv
          (lowerFamily A (trimPullbackTriple T qY h E'))).toSeq.length →
        (MaxContactStep.coverSeq (trimPullbackTriple T qY h E') hpbv hinv
          (lowerFamily A (trimPullbackTriple T qY h E'))).toSeq.center i ≠ ⊤ :=
      fun i hi => hsf.center_ne_top (trimPullbackTriple T qY h E') hypS₂ i hi
    have hsmc₁ : AlgebraicGeometry.Smooth
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv) :=
      MaxContactStep.smooth_coverMap_of_valid _ htrimv
    have hsmc₂ : AlgebraicGeometry.Smooth
        (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv) :=
      MaxContactStep.smooth_coverMap_of_valid _ hpbv
    have hpbf := @smooth_and_surjective_pullback T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)
      (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv)
      hsmc₁ hsmc₂ hsu₁
    have hbdT : ∀ D ∈ (MaxContactBody.trim T).boundary, D ≠ ⊤ :=
      boundary_ne_top_of_eq (trim_eq_withBoundary_deleteUnits T).symm
        (fun D hD => ne_top_of_mem_deleteUnits T.boundary D hD)
    have hbdP : ∀ D ∈ (trimPullbackTriple T qY h E').boundary, D ≠ ⊤ :=
      fun D hD => ne_top_of_mem_deleteUnits E' D hD
    have hmax₁ : MaxOrderEq (MaxContactBody.trim T).ideal (MaxContactBody.trim T).mult :=
      ⟨hypS₁.orderLE, hypS₁.coSupport_nonempty⟩
    have hmax₂ : MaxOrderEq (trimPullbackTriple T qY h E').ideal
        (trimPullbackTriple T qY h E').mult :=
      ⟨hypS₂.orderLE, hypS₂.coSupport_nonempty⟩
    have hcord₁ := orderAt_coverTriple_le hstar0 horder (MaxContactBody.trim T) htrimv hord hmax₁
    have hcord₂ := orderAt_coverTriple_le hstar0 horder (trimPullbackTriple T qY h E') hpbv
      hord₂ hmax₂
    have hdeleq := @deletionTriple_coverTriple_eq T Y qY h ‹AlgebraicGeometry.Smooth h› hq E' hE
      htrimv hpbv hsu₂ hpbf.2.2
    rw [he₁, he₂]
    refine isPullbackSeq_of_coverDescent h
      (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv)
      (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv)
      hfl₁ hsu₁ hfl₂ hsu₂
      (MaxContactStep.coverSeq (MaxContactBody.trim T) htrimv hinv
        (lowerFamily A (MaxContactBody.trim T))).toSeq
      (MaxContactStep.coverSeq (trimPullbackTriple T qY h E') hpbv hinv
        (lowerFamily A (trimPullbackTriple T qY h E'))).toSeq
      d₁.toSeq d₂.toSeq hd₁' hd₂' hne₂ ?_
    intro v v' hvv hvv'
    exact prune_equiv_of_deletion hinv P hmono A B hspec hshift hstar0 hin hMC hAdm hdel htv
      (MaxContactBody.trim T) (trimPullbackTriple T qY h E') htrimv hpbv hP hP'
      hord hord₂ hypS₁.coSupport_nonempty hypS₂.coSupport_nonempty hbdT hbdP
      hsu₁ hsu₂ hcord₁ hcord₂
      (Limits.pullback.snd (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv ≫ h)
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
      (Limits.pullback.fst (MaxContactStep.coverMap (trimPullbackTriple T qY h E') hpbv ≫ h)
        (MaxContactStep.coverMap (MaxContactBody.trim T) htrimv))
      hpbf.2.1 hpbf.1 hdeleq hqc hdimfp v v' hvv hvv'

end MaxContactFunctor

end Hironaka

end
