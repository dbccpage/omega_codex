import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.ChartMapProperties
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectA
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarCover
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem IsStrictPullbackSeq.congr_hom {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : BlowupSeq X'} {s : BlowupSeq X} (h : IsStrictPullbackSeq g t s) (hg : g = g') :
    IsStrictPullbackSeq g' t s := by
  subst hg
  exact h

theorem IsStrictPullbackSeq.congr_upper {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSeq X'} {s : BlowupSeq X} (h : IsStrictPullbackSeq g t s) (ht : t = t') :
    IsStrictPullbackSeq g t' s := by
  subst ht
  exact h

theorem IsStrictPullbackSeq.congr_lower {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSeq X'} {s s' : BlowupSeq X} (h : IsStrictPullbackSeq g t s) (hs : s = s') :
    IsStrictPullbackSeq g t s' := by
  subst hs
  exact h

theorem IsStrictPullbackSeq.cancelBaseChange {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : BlowupSeq Q} {s : BlowupSeq X}
    (hu : IsStrictPullbackSeq (φ ≫ h) u s) :
    IsStrictPullbackSeq φ u (s.baseChangeSeq h) := by
  have ht : IsStrictPullbackSeq h (s.baseChangeSeq h) s :=
    isStrictPullbackSeq_baseChangeSeq s h
  have hw : IsStrictPullbackSeq φ ((s.baseChangeSeq h).baseChangeSeq φ) (s.baseChangeSeq h) :=
    isStrictPullbackSeq_baseChangeSeq (s.baseChangeSeq h) φ
  have hwc : IsStrictPullbackSeq (φ ≫ h) ((s.baseChangeSeq h).baseChangeSeq φ) s := hw.comp ht
  exact hw.equiv_upper (hwc.unique hu)

theorem comap_ne_top_iff_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h hJ
    apply h
    rw [hJ, htop]
  · intro hJ h
    apply hJ
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace MaxContactFunctor

theorem isAdmissibleHypersurface_of_eq_triple {T₁ T₂ : MarkedTriple.{u}} (hT : T₁ = T₂)
    (hft₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.structMap)
    (hft₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.structMap)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := hft₂;
      IsAdmissibleHypersurface T₂.base T₂.structMap T₂.ideal T₂.mult H₂) :
    haveI := hft₁;
      IsAdmissibleHypersurface T₁.base T₁.structMap T₁.ideal T₁.mult H₁ := by
  subst hT
  have hHe : H₁ = H₂ := eq_of_heq hH
  subst hHe
  exact h

theorem orderReduction_lemma13 {T₁ T₂ : MarkedTriple.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : CoordinatesDef2 T₂.structMap L₂) :
    CoordinatesDef2 T₁.structMap L₁ := by
  subst hT
  have hLe : L₁ = L₂ := eq_of_heq hL
  subst hLe
  exact h

theorem coSupport_comap_eq_empty (T : MarkedTriple.{u}) (hv : T.Valid) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    coSupport (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases hv
    assumption
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hv
    assumption
  rw [coSupport_comap T.base T.structMap h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem callTriple_dim_le (hstar : _root_.Hironaka.StarFacts.{u})
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (MaxContactStep.callTriple S s hft extra keep).dim ≤ S.dim :=
  hstar.schemeDim_level_le S hV s.toMarkedSeq s.length le_rfl

private theorem callStep_lowerFamily_congr (hstar : _root_.Hironaka.StarFacts.{u})
    (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u}) (T₁ T₂ : MarkedTriple.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid) (hS : S.dim ≤ T₁.dim)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep callIdx : ℕ) :
    MaxContactBody.callStep hinv T₁ (lowerFamily A T₁) S s extra keep callIdx =
      MaxContactBody.callStep hinv T₂ (lowerFamily A T₂) S s extra keep callIdx := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap)
  · have h1 : (MaxContactStep.callTriple S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (callTriple_dim_le hstar S hV s hft extra keep) hS
    exact (MaxContactStep.callStep_eq_appendData hinv T₁ (lowerFamily A T₁) S s extra keep callIdx
        hft h1).trans
      (MaxContactStep.callStep_eq_appendData hinv T₂ (lowerFamily A T₂) S s extra keep callIdx
        hft (le_trans h1 hdim)).symm
  · exact (MaxContactStep.callStep_of_not_locallyOfFiniteType hinv T₁ (lowerFamily A T₁) S s extra
        keep callIdx hft).trans
      (MaxContactStep.callStep_of_not_locallyOfFiniteType hinv T₂ (lowerFamily A T₂) S s extra
        keep callIdx hft).symm

private theorem stepTwoLoop_lowerFamily_congr (hstar : _root_.Hironaka.StarFacts.{u})
    (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u}) (T₁ T₂ : MarkedTriple.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    MaxContactBody.stepTwoLoop hinv T₁ (lowerFamily A T₁) S j =
      MaxContactBody.stepTwoLoop hinv T₂ (lowerFamily A T₂) S j := by
  induction j with
  | zero =>
    rw [MaxContactStep.stepTwoLoop_zero hinv T₁ (lowerFamily A T₁) S,
      MaxContactStep.stepTwoLoop_zero hinv T₂ (lowerFamily A T₂) S]
  | succ n ih =>
    rw [MaxContactStep.stepTwoLoop_succ hinv T₁ (lowerFamily A T₁) S n,
      MaxContactStep.stepTwoLoop_succ hinv T₂ (lowerFamily A T₂) S n, ih]
    exact callStep_lowerFamily_congr hstar hinv A T₁ T₂ hdim S hV hS
      (MaxContactBody.stepTwoLoop hinv T₂ (lowerFamily A T₂) S n) [] 0 n

theorem stepTwo_lowerFamily_congr (hstar : _root_.Hironaka.StarFacts.{u})
    (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u}) (T₁ T₂ : MarkedTriple.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    MaxContactBody.stepTwo hinv T₁ (lowerFamily A T₁) S H =
      MaxContactBody.stepTwo hinv T₂ (lowerFamily A T₂) S H := by
  rw [MaxContactStep.stepTwo_eq_callStep hinv T₁ (lowerFamily A T₁) S H,
    MaxContactStep.stepTwo_eq_callStep hinv T₂ (lowerFamily A T₂) S H,
    stepTwoLoop_lowerFamily_congr hstar hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact callStep_lowerFamily_congr hstar hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem stepTwo_toBlowupSeq_heq (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → ℕ → S.Seq)
    {S₁ S₂ : MarkedTriple.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (MaxContactBody.stepTwo hinv T rc S₁ H₁).toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T rc S₂ H₂).toMarkedSeq.toBlowupSeq := by
  subst hS
  have hHe : H₁ = H₂ := eq_of_heq hH
  subst hHe
  exact HEq.refl _

def MarkingDescends (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) : Prop :=
  ∀ (T : MarkedTriple.{u}) (h : Hyp P T) (d : BlowupData T.scheme),
    IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toSeq d.toSeq →
      d.IsMarked T.structMap T.ideal T.mult T.boundary

def CoverFaithfullyFlat (P : ℕ → Prop) : Prop :=
  ∀ (T : MarkedTriple.{u}) (h : Hyp P T),
    AlgebraicGeometry.Surjective (MaxContactStep.coverMap T h.valid) ∧
      AlgebraicGeometry.Flat (MaxContactStep.coverMap T h.valid)

def TrimValid : Prop :=
  ∀ T : MarkedTriple.{u}, T.Valid → (MaxContactBody.trim T).Valid

def TrimMarkingStable : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid → ∀ d : BlowupData T.scheme,
    d.IsMarked T.structMap T.ideal T.mult (MaxContactBody.trim T).boundary →
      d.IsMarked T.structMap T.ideal T.mult T.boundary

theorem markingDescends_of_descentFacts {hinv : IsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → Principalization.{u}} {B : Principalization.{u}}
    (hd : DescentFacts hinv P A B) : MarkingDescends hinv P A := by
  intro T h d hpb
  have hm : d.IsMarked T.structMap (MaxContactStep.tunedIdeal T h.valid)
      (MaxContactStep.tuneMult T) T.boundary := hd.isMarked T h d hpb
  exact ((tuning_compare hinv P A B hd T h d).1).mpr hm

theorem coverFaithfullyFlat_of_descentFacts {hinv : IsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → Principalization.{u}} {B : Principalization.{u}}
    (hd : DescentFacts hinv P A B) : CoverFaithfullyFlat.{u} P := by
  intro T h
  exact ⟨hd.surjective_coverMap T h, hd.flat_coverMap T h⟩

theorem trimValid_of_descentFacts {hinv : IsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → Principalization.{u}} {B : Principalization.{u}}
    (hd : DescentFacts hinv P A B) : TrimValid.{u} := by
  intro T hT
  exact hd.valid_trim T hT

theorem trimMarkingStable_of_descentFacts {hinv : IsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → Principalization.{u}} {B : Principalization.{u}}
    (hd : DescentFacts hinv P A B) : TrimMarkingStable.{u} := by
  intro T hv d hm
  exact hd.isMarked_of_trim T hv d T.ideal T.mult hm

theorem Hyp.trimValid {P : ℕ → Prop} {T : MarkedTriple.{u}} (h : Hyp P T)
    (htv : TrimValid.{u}) : Hyp P (MaxContactBody.trim T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.dim_prop
  · exact h.orderLE
  · exact h.coSupport_nonempty

theorem exists_blowupData_coverSeq_trim {hinv : IsoInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → Principalization.{u}} (hstar : StarFacts hinv P A)
    (hdesc : MarkingDescends hinv P A) (htv : TrimValid.{u}) (htm : TrimMarkingStable.{u})
    (T : MarkedTriple.{u}) (h : Hyp P T) :
    ∃ d : BlowupData T.scheme,
      IsStrictPullbackSeq
          (MaxContactStep.coverMap (MaxContactBody.trim T) (h.trimValid htv).valid)
          (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trimValid htv).valid hinv
            (lowerFamily A (MaxContactBody.trim T))).toSeq d.toSeq ∧
        (mainFunctor hinv A T).toBlowupSeq = d.toSeq := by
  obtain ⟨d0, hd0⟩ := hstar.descends (MaxContactBody.trim T) (h.trimValid htv)
  obtain ⟨d, hdsome⟩ :=
    MaxContactStep.exists_descend_eq_some
      (T := MaxContactBody.trim T)
      (S := MaxContactStep.coverTriple (MaxContactBody.trim T) (h.trimValid htv).valid)
      (MaxContactStep.coverMap (MaxContactBody.trim T) (h.trimValid htv).valid)
      (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trimValid htv).valid hinv
        (lowerFamily A (MaxContactBody.trim T)))
      ⟨d0, hd0⟩
  have hpb : IsStrictPullbackSeq
      (MaxContactStep.coverMap (MaxContactBody.trim T) (h.trimValid htv).valid)
      (MaxContactStep.coverSeq (MaxContactBody.trim T) (h.trimValid htv).valid hinv
        (lowerFamily A (MaxContactBody.trim T))).toSeq d.toSeq :=
    MaxContactStep.isStrictPullbackSeq_of_descend_eq_some _ _ hdsome
  have hm0 : d.IsMarked (MaxContactBody.trim T).structMap (MaxContactBody.trim T).ideal
      (MaxContactBody.trim T).mult (MaxContactBody.trim T).boundary :=
    hdesc (MaxContactBody.trim T) (h.trimValid htv) d hpb
  have hm : d.IsMarked T.structMap T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [mainFunctor_apply,
    MaxContactStep.body_eq_remarkTriple hinv T (lowerFamily A T) h.valid h.coSupport_ne_empty
      (h.trimValid htv).valid d hdsome]
  exact MaxContactStep.remarkTriple_toBlowupSeq T d hm

theorem isStrictPullbackSeq_of_eq_triple (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u}) {T₁ T₂ : MarkedTriple.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.Valid) (hv₂ : T₂.Valid) (d : BlowupData T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : BlowupSeq Z)
    (hcrit : ∀ e : BlowupData T₂.scheme,
      IsStrictPullbackSeq (MaxContactStep.coverMap T₂ hv₂)
          (MaxContactStep.coverSeq T₂ hv₂ hinv (lowerFamily A T₂)).toSeq e.toSeq →
        IsStrictPullbackSeq ψ e.toSeq w)
    (hd : IsStrictPullbackSeq (MaxContactStep.coverMap T₁ hv₁)
      (MaxContactStep.coverSeq T₁ hv₁ hinv (lowerFamily A T₁)).toSeq d.toSeq) :
    IsStrictPullbackSeq (eqToHom (congrArg MarkedTriple.scheme hT) ≫ ψ) d.toSeq w := by
  cases hT
  have h : IsStrictPullbackSeq ψ d.toSeq w := hcrit d hd
  refine h.congr_hom ?_
  simp

end MaxContactFunctor

end Hironaka

end
