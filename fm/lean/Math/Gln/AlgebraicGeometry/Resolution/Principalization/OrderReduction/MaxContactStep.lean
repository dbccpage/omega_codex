import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace Hironaka

namespace MaxContactStep

noncomputable def tunedIdeal (T : MarkedTriple.{u}) (hv : T.Valid) : T.scheme.IdealSheafData :=
  @tuned T.base _ _ T.scheme T.structMap hv.locallyOfFiniteType T.ideal T.mult

abbrev tuneMult (T : MarkedTriple.{u}) : ℕ := tuneExp T.mult

noncomputable def coverData (T : MarkedTriple.{u}) (hv : T.Valid) :
    MaxContactBody.CoverData T :=
  MaxContactBody.chosenCover T hv.locallyOfFiniteType (tunedIdeal T hv) (tuneMult T)

theorem isGoodCover_chosenCover (T : MarkedTriple.{u})
    (hft : LocallyOfFiniteType T.structMap) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : MaxContactBody.CoverData T, MaxContactBody.IsGoodCover T D hft W μ) :
    MaxContactBody.IsGoodCover T (MaxContactBody.chosenCover T hft W μ) hft W μ := by
  have he : MaxContactBody.chosenCover T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem isGoodCover_coverData (T : MarkedTriple.{u}) (hv : T.Valid)
    (h : ∃ D : MaxContactBody.CoverData T,
      MaxContactBody.IsGoodCover T D hv.locallyOfFiniteType (tunedIdeal T hv) (tuneMult T)) :
    MaxContactBody.IsGoodCover T (coverData T hv) hv.locallyOfFiniteType
      (tunedIdeal T hv) (tuneMult T) :=
  isGoodCover_chosenCover T hv.locallyOfFiniteType (tunedIdeal T hv) (tuneMult T) h

@[reducible] noncomputable def coverMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverData T hv).total ⟶ T.scheme :=
  (coverData T hv).totalMap

theorem coverMap_eq (T : MarkedTriple.{u}) (hv : T.Valid) :
    coverMap T hv = opensCoprodDesc T.scheme (coverData T hv).opens := rfl

theorem etale_coverMap_of_valid (T : MarkedTriple.{u}) (hv : T.Valid) :
    Etale (coverMap T hv) := by
  rw [coverMap_eq]
  exact etale_opensCoprodDesc T.scheme (coverData T hv).opens

instance instEtaleCoverMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    Etale (coverMap T hv) :=
  etale_coverMap_of_valid T hv

theorem smooth_coverMap_of_valid (T : MarkedTriple.{u}) (hv : T.Valid) :
    AlgebraicGeometry.Smooth (coverMap T hv) := by
  have : Etale (coverMap T hv) := etale_coverMap_of_valid T hv
  infer_instance

instance instSmoothCoverMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    AlgebraicGeometry.Smooth (coverMap T hv) :=
  smooth_coverMap_of_valid T hv

theorem flat_coverMap_of_valid (T : MarkedTriple.{u}) (hv : T.Valid) :
    AlgebraicGeometry.Flat (coverMap T hv) := by
  have : Etale (coverMap T hv) := etale_coverMap_of_valid T hv
  infer_instance

instance instFlatCoverMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    AlgebraicGeometry.Flat (coverMap T hv) :=
  flat_coverMap_of_valid T hv

theorem locallyOfFiniteType_coverMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    LocallyOfFiniteType (coverMap T hv) := by
  rw [coverMap_eq]
  exact locallyOfFiniteType_opensCoprodDesc T.scheme (coverData T hv).opens

instance instLocallyOfFiniteTypeCoverMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    LocallyOfFiniteType (coverMap T hv) :=
  locallyOfFiniteType_coverMap T hv

theorem surjective_coverMap_of_good (T : MarkedTriple.{u}) (hv : T.Valid)
    (h : MaxContactBody.IsGoodCover T (coverData T hv) hv.locallyOfFiniteType
      (tunedIdeal T hv) (tuneMult T)) :
    Surjective (coverMap T hv) := by
  rw [coverMap_eq]
  exact surjective_opensCoprodDesc T.scheme (coverData T hv).opens h.covers

@[reducible] noncomputable def coverContact (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverData T hv).total.IdealSheafData :=
  (coverData T hv).glueIdeal

noncomputable def coverTriple (T : MarkedTriple.{u}) (hv : T.Valid) : MarkedTriple.{u} :=
  (coverData T hv).triple (tunedIdeal T hv) (tuneMult T)

@[simp] theorem coverTriple_scheme (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverTriple T hv).scheme = (coverData T hv).total := rfl

@[simp] theorem coverTriple_base (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverTriple T hv).base = T.base := rfl

@[simp] theorem coverTriple_structMap (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverTriple T hv).structMap = coverMap T hv ≫ T.structMap := rfl

@[simp] theorem coverTriple_ideal (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverTriple T hv).ideal = (tunedIdeal T hv).comap (coverMap T hv) := rfl

@[simp] theorem coverTriple_mult (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverTriple T hv).mult = tuneMult T := rfl

@[simp] theorem coverTriple_boundary (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverTriple T hv).boundary = T.boundary.map (fun D => D.comap (coverMap T hv)) := rfl

@[simp] theorem coverTriple_dim (T : MarkedTriple.{u}) (hv : T.Valid) :
    (coverTriple T hv).dim = schemeDim (coverData T hv).total := rfl

noncomputable def coverSeq (T : MarkedTriple.{u}) (hv : T.Valid) (hinv : IsoInvariance.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) :
    MarkedBlowupData (coverTriple T hv).structMap (coverTriple T hv).ideal
      (coverTriple T hv).mult (coverTriple T hv).boundary :=
  MaxContactBody.stepTwo hinv T rc (coverTriple T hv) (coverContact T hv)

theorem coverSeq_eq (T : MarkedTriple.{u}) (hv : T.Valid) (hinv : IsoInvariance.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) :
    coverSeq T hv hinv rc =
      MaxContactBody.stepTwo hinv T rc (coverTriple T hv) (coverContact T hv) := rfl

theorem isStrictPullbackSeq_of_descend_eq_some {T S : MarkedTriple.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) {d : BlowupData T.scheme}
    (hd : MaxContactBody.descend T S φ s = some d) :
    IsStrictPullbackSeq φ s.toBlowupData.toSeq d.toSeq := by
  by_cases hex : ∃ e : BlowupData T.scheme, IsStrictPullbackSeq φ s.toBlowupData.toSeq e.toSeq
  · have he : MaxContactBody.descend T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : MaxContactBody.descend T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem exists_descend_eq_some {T S : MarkedTriple.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (h : ∃ d : BlowupData T.scheme, IsStrictPullbackSeq φ s.toBlowupData.toSeq d.toSeq) :
    ∃ d : BlowupData T.scheme, MaxContactBody.descend T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem descend_eq_none {T S : MarkedTriple.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : BlowupData T.scheme, IsStrictPullbackSeq φ s.toBlowupData.toSeq d.toSeq) :
    MaxContactBody.descend T S φ s = none :=
  dif_neg h

theorem remarkTriple_eq_toMarkedSeq (T : MarkedTriple.{u}) (d : BlowupData T.scheme)
    (h : d.IsMarked T.structMap T.ideal T.mult T.boundary) :
    MaxContactBody.remarkTriple T d =
      (d.toMarkedData T.structMap T.ideal T.mult T.boundary h).toMarkedSeq :=
  dif_pos h

theorem remarkTriple_eq_emptySeq (T : MarkedTriple.{u}) (d : BlowupData T.scheme)
    (h : ¬ d.IsMarked T.structMap T.ideal T.mult T.boundary) :
    MaxContactBody.remarkTriple T d = MaxContactBody.emptySeq T :=
  dif_neg h

theorem remarkTriple_toBlowupSeq (T : MarkedTriple.{u}) (d : BlowupData T.scheme)
    (h : d.IsMarked T.structMap T.ideal T.mult T.boundary) :
    (MaxContactBody.remarkTriple T d).toBlowupSeq = d.toSeq := by
  rw [remarkTriple_eq_toMarkedSeq T d h,
    BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq]

theorem body_eq_remarkTriple (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (hv : T.Valid)
    (hne : coSupport T.ideal T.mult ≠ ∅)
    (htrim : (MaxContactBody.trim T).Valid) (d : BlowupData T.scheme)
    (hd : MaxContactBody.descend (MaxContactBody.trim T)
        (coverTriple (MaxContactBody.trim T) htrim)
        (coverMap (MaxContactBody.trim T) htrim)
        (coverSeq (MaxContactBody.trim T) htrim hinv rc) = some d) :
    MaxContactBody.body hinv T rc = MaxContactBody.remarkTriple T d := by
  have key : MaxContactBody.bodyMain hinv T rc hv = MaxContactBody.remarkTriple T d := by
    show (match MaxContactBody.descend (MaxContactBody.trim T)
            (coverTriple (MaxContactBody.trim T) htrim)
            (coverMap (MaxContactBody.trim T) htrim)
            (coverSeq (MaxContactBody.trim T) htrim hinv rc) with
          | some e => MaxContactBody.remarkTriple T e
          | none => MaxContactBody.emptySeq T) = MaxContactBody.remarkTriple T d
    rw [hd]
  unfold MaxContactBody.body
  rw [dif_pos hv, if_neg hne, key]

theorem body_eq_toMarkedSeq (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (hv : T.Valid)
    (hne : coSupport T.ideal T.mult ≠ ∅)
    (htrim : (MaxContactBody.trim T).Valid) (d : BlowupData T.scheme)
    (hd : MaxContactBody.descend (MaxContactBody.trim T)
        (coverTriple (MaxContactBody.trim T) htrim)
        (coverMap (MaxContactBody.trim T) htrim)
        (coverSeq (MaxContactBody.trim T) htrim hinv rc) = some d)
    (hm : d.IsMarked T.structMap T.ideal T.mult T.boundary) :
    MaxContactBody.body hinv T rc =
      (d.toMarkedData T.structMap T.ideal T.mult T.boundary hm).toMarkedSeq := by
  rw [body_eq_remarkTriple hinv T rc hv hne htrim d hd, remarkTriple_eq_toMarkedSeq T d hm]

theorem body_eq_emptySeq (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (hv : T.Valid)
    (hne : coSupport T.ideal T.mult ≠ ∅)
    (htrim : (MaxContactBody.trim T).Valid)
    (hd : MaxContactBody.descend (MaxContactBody.trim T)
        (coverTriple (MaxContactBody.trim T) htrim)
        (coverMap (MaxContactBody.trim T) htrim)
        (coverSeq (MaxContactBody.trim T) htrim hinv rc) = none) :
    MaxContactBody.body hinv T rc = MaxContactBody.emptySeq T := by
  have key : MaxContactBody.bodyMain hinv T rc hv = MaxContactBody.emptySeq T := by
    show (match MaxContactBody.descend (MaxContactBody.trim T)
            (coverTriple (MaxContactBody.trim T) htrim)
            (coverMap (MaxContactBody.trim T) htrim)
            (coverSeq (MaxContactBody.trim T) htrim hinv rc) with
          | some e => MaxContactBody.remarkTriple T e
          | none => MaxContactBody.emptySeq T) = MaxContactBody.emptySeq T
    rw [hd]
  unfold MaxContactBody.body
  rw [dif_pos hv, if_neg hne, key]

@[simp] theorem emptySeq_length (T : MarkedTriple.{u}) :
    (MaxContactBody.emptySeq T).length = 0 :=
  emptyMarkedData_toMarkedSeq_length T.structMap T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem remarkData_eq_some (s : MarkedBlowupData p I m E) (d : BlowupData (s.obj s.length))
    (h : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactBody.remarkData s d =
      some (d.toMarkedData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem remarkData_eq_none (s : MarkedBlowupData p I m E) (d : BlowupData (s.obj s.length))
    (h : ¬ d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactBody.remarkData s d = none :=
  dif_neg h

theorem appendData_eq_concat (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (d : BlowupData (s.obj s.length))
    (h : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactBody.appendData hinv s d =
      s.concat (d.toMarkedData (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := remarkData_eq_some s d h
  show (match MaxContactBody.remarkData s d with
        | some t => s.concat t hinv
        | none => s) = _
  rw [hr]

theorem appendData_eq_self (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (d : BlowupData (s.obj s.length))
    (h : ¬ d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactBody.appendData hinv s d = s := by
  have hr := remarkData_eq_none s d h
  show (match MaxContactBody.remarkData s d with
        | some t => s.concat t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def callTriple (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : MarkedTriple.{u} :=
  MaxContactBody.derivedTriple S s hft extra keep

@[simp] theorem callTriple_scheme (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (callTriple S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem callTriple_mult (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (callTriple S s hft extra keep).mult = tuneExp S.mult := rfl

@[simp] theorem callTriple_boundary (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (callTriple S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem callTriple_structMap (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (callTriple S s hft extra keep).structMap = s.proj s.length ≫ S.structMap := rfl

theorem callStep_eq_appendData (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (callIdx : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hdim : (callTriple S s hft extra keep).dim ≤ T.dim) :
    MaxContactBody.callStep hinv T rc S s extra keep callIdx =
      MaxContactBody.appendData hinv s
        (BlowupData.ofSeq (rc (callTriple S s hft extra keep) hdim callIdx).toBlowupSeq) := by
  unfold MaxContactBody.callStep
  rw [dif_pos hft]
  exact dif_pos hdim

theorem callStep_of_not_locallyOfFiniteType (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (callIdx : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.structMap)) :
    MaxContactBody.callStep hinv T rc S s extra keep callIdx = s := by
  unfold MaxContactBody.callStep
  exact dif_neg hft

theorem callStep_of_not_dim_le (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (callIdx : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hdim : ¬ (callTriple S s hft extra keep).dim ≤ T.dim) :
    MaxContactBody.callStep hinv T rc S s extra keep callIdx = s := by
  unfold MaxContactBody.callStep
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem stepTwoLoop_zero (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u}) :
    MaxContactBody.stepTwoLoop hinv T rc S 0 =
      emptyMarkedData S.structMap S.ideal S.mult S.boundary := rfl

theorem stepTwoLoop_succ (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u}) (j : ℕ) :
    MaxContactBody.stepTwoLoop hinv T rc S (j + 1) =
      MaxContactBody.callStep hinv T rc S (MaxContactBody.stepTwoLoop hinv T rc S j) [] 0 j := rfl

theorem stepTwo_eq_callStep (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u})
    (H : S.scheme.IdealSheafData) :
    MaxContactBody.stepTwo hinv T rc S H =
      MaxContactBody.callStep hinv T rc S
        (MaxContactBody.stepTwoLoop hinv T rc S S.boundary.length)
        [MaxContactBody.finalTracked (MaxContactBody.stepTwoLoop hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end MaxContactStep

end Hironaka
