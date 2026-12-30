import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothRegular
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

structure StarFacts : Prop where
  strictTransform_admissible :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      CoordinatesDef1 p Z E → IsBlowup π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ coSupport A μ →
        exceptionalIdeal π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, IsAdmissibleHypersurface k p A μ H →
          IsAdmissibleHypersurface k (π ≫ p) A₁ μ (strictTransform π Z H)
  coSupport_le_preimage :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), IsBlowup π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        exceptionalIdeal π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ coSupport A μ →
        coSupport A₁ μ ⊆ (⇑π.base) ⁻¹' coSupport A μ
  schemeDim_level_le :
    ∀ T : MarkedTriple.{u}, T.Valid → ∀ (s : T.Seq) (i : ℕ), i ≤ s.toBlowupSeq.length →
      schemeDim (s.toBlowupSeq.obj i) ≤ T.dim
  exists_goodCover :
    ∀ (T : MarkedTriple.{u}) (hv : T.Valid),
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : MaxContactBody.CoverData T,
        MaxContactBody.IsGoodCover T D hv.locallyOfFiniteType
          (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T)
  orderReductionField4 :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      CoordinatesDef2 p (H :: N) → CoordinatesDef1 p Z N → H ≤ Z →
      CoordinatesDef1 p Z (H :: N)
  valid_level :
    ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (s : T.Seq) (i : ℕ), i ≤ s.toBlowupSeq.length →
      (T.level s i).Valid
  orderAt_level_le :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.Seq) (i : ℕ), i ≤ s.toBlowupSeq.length →
        ∀ x : ↥(s.toBlowupSeq.obj i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞)
  coverTriple_dim_le :
    ∀ (T : MarkedTriple.{u}) (hv : T.Valid),
      schemeDim (MaxContactStep.coverTriple T hv).scheme ≤ T.dim
  coverTriple_valid :
    ∀ (T : MarkedTriple.{u}) (hv : T.Valid),
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
        (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T) →
      (MaxContactStep.coverTriple T hv).Valid
  coverContact_admissible :
    ∀ (T : MarkedTriple.{u}) (hv : T.Valid),
      MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
        (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (MaxContactStep.coverTriple T hv).structMap],
        IsAdmissibleHypersurface (MaxContactStep.coverTriple T hv).base
          (MaxContactStep.coverTriple T hv).structMap
          (MaxContactStep.coverTriple T hv).ideal (MaxContactStep.tuneMult T)
          (MaxContactStep.coverContact T hv)
  orderReductionField3 :
    ∀ (T : MarkedTriple.{u}) (hv : T.Valid),
      MaxContactBody.IsGoodCover T (MaxContactStep.coverData T hv) hv.locallyOfFiniteType
        (MaxContactStep.tunedIdeal T hv) (MaxContactStep.tuneMult T) →
      CoordinatesDef2 (MaxContactStep.coverTriple T hv).structMap
        [MaxContactStep.coverContact T hv]
  tuning : TuningFacts.{u}

theorem StarFacts.markedData_dim_le (hf : StarFacts.{u}) {S : MarkedTriple.{u}} (hv : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    schemeDim (s.obj i) ≤ S.dim :=
  hf.schemeDim_level_le S hv s.toMarkedSeq i (by simpa using hi)

theorem StarFacts.callTriple_dim_le (hf : StarFacts.{u}) {T S : MarkedTriple.{u}} (hv : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (MaxContactStep.callTriple S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.markedData_dim_le hv s s.length le_rfl) hdim

private theorem admissibleHypersurface_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : IsAdmissibleHypersurface k p A m H) :
    IsAdmissibleHypersurface k q A m H := by
  subst h
  exact hH

theorem StarFacts.strictTransform_admissible_level (hf : StarFacts.{u}) {T : MarkedTriple.{u}}
    (hv : T.Valid) (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.Seq) (i : ℕ) (hi : i < s.toBlowupSeq.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.stageMap i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.stageMap (i + 1))]
    (H : (s.toBlowupSeq.obj i).IdealSheafData)
    (hH : IsAdmissibleHypersurface T.base (s.stageMap i) (s.ideal i) T.mult H) :
    IsAdmissibleHypersurface T.base (s.stageMap (i + 1)) (s.ideal (i + 1)) T.mult
      (strictTransform (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i) H) := by
  have hi' : i ≤ s.toBlowupSeq.length := le_of_lt hi
  have hvi := hf.valid_level T hv s i hi'
  have hvi1 := hf.valid_level T hv s (i + 1) hi
  have : CharZero T.base := hv.charZero
  have : AlgebraicGeometry.Smooth (s.stageMap i) := hvi.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj (i + 1)) := hvi1.isNoetherian
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSeq.obj (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.toBlowupSeq.blowupMap i ≫ s.stageMap i) := by
    rw [← MarkedBlowupSeq.stageMap_succ]
    infer_instance
  have hsnc : CoordinatesDef1 (s.stageMap i) (s.toBlowupSeq.center i) (s.boundary i) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact s.markedOrderReductionField1 i hi
  have key := hf.strictTransform_admissible T.base (s.stageMap i)
    (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i) (s.boundary i) hsnc
    (s.toBlowupSeq.isBlowup_blowupMap i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    hv.one_le_mult (hf.orderAt_level_le T hv hord s i hi') (s.center_order i hi)
    (s.ideal_succ i hi) H hH
  exact admissibleHypersurface_congr (MarkedBlowupSeq.stageMap_succ s i).symm key

theorem StarFacts.orderReduction_lemma4 (hf : StarFacts.{u}) {T : MarkedTriple.{u}}
    (s : T.Seq) (i : ℕ) (hi : i < s.toBlowupSeq.length)
    [AlgebraicGeometry.Smooth (s.stageMap i)]
    (H : (s.toBlowupSeq.obj i).IdealSheafData)
    (N : List (s.toBlowupSeq.obj i).IdealSheafData)
    (hsnc : CoordinatesDef2 (s.stageMap i) (H :: N))
    (hZN : CoordinatesDef1 (s.stageMap i) (s.toBlowupSeq.center i) N)
    (hHZ : H ≤ s.toBlowupSeq.center i) :
    CoordinatesDef1 (s.stageMap i) (s.toBlowupSeq.center i) (H :: N) := by
  have hsm : AlgebraicGeometry.Smooth
      ((s.toBlowupSeq.center i).subschemeι ≫ s.stageMap i) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact s.center_smooth i hi
  exact hf.orderReductionField4 T.base (s.stageMap i) (s.toBlowupSeq.center i) H N hsm hsnc hZN hHZ

theorem le_of_support_subset_of_smoothCenter {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (hZ : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    vanishingIdeal_support_of_smooth p Z hZ
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have hgc := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := hgc.mp hle
  rw [hZ'] at h2
  exact h2

theorem StarFacts.le_center_of_support_subset (hf : StarFacts.{u}) {T : MarkedTriple.{u}}
    (hv : T.Valid) (s : T.Seq) (i : ℕ) (hi : i < s.toBlowupSeq.length)
    (J : (s.toBlowupSeq.obj i).IdealSheafData)
    (hsupp : ((s.toBlowupSeq.center i).support : Set ↥(s.toBlowupSeq.obj i))
      ⊆ (J.support : Set ↥(s.toBlowupSeq.obj i))) :
    J ≤ s.toBlowupSeq.center i := by
  have : CharZero T.base := hv.charZero
  have hsm : AlgebraicGeometry.Smooth (s.stageMap i) :=
    (hf.valid_level T hv s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.toBlowupSeq.center i).subschemeι ≫ s.stageMap i) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact s.center_smooth i hi
  exact le_of_support_subset_of_smoothCenter (s.stageMap i) (s.toBlowupSeq.center i) J hc hsupp

theorem StarFacts.radicalCenters (hf : StarFacts.{u}) {T : MarkedTriple.{u}}
    (hv : T.Valid) (s : T.Seq) : RadicalCenters s := by
  intro i hi
  exact fun J hsupp => hf.le_center_of_support_subset hv s i hi J hsupp

theorem StarFacts.radicalCenters_markedData (hf : StarFacts.{u}) {S : MarkedTriple.{u}}
    (hv : S.Valid) (u : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) :
    RadicalCenters u.toMarkedSeq :=
  hf.radicalCenters hv u.toMarkedSeq

end Hironaka
