import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.FieldExtChart
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem locallyOfFiniteType_baseChangeStructMap {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructMap p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (specMapExt k K))
    (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p))

theorem quasiCompact_baseChangeStructMap {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (baseChangeStructMap p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (specMapExt k K))
    (inferInstanceAs (AlgebraicGeometry.QuasiCompact p))

theorem smooth_baseChangeStructMap {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.Smooth (baseChangeStructMap p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (specMapExt k K))
    (inferInstanceAs (AlgebraicGeometry.Smooth p))

structure EmbeddingDatum (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) where
  ambient : Scheme.{u}
  ambientStruct : ambient ⟶ Spec (CommRingCat.of k)
  emb : Y ⟶ ambient
  isAffine_ambient : AlgebraicGeometry.IsAffine ambient
  smooth_ambientStruct : AlgebraicGeometry.Smooth ambientStruct
  locallyOfFiniteType_ambientStruct : AlgebraicGeometry.LocallyOfFiniteType ambientStruct
  quasiCompact_ambientStruct : AlgebraicGeometry.QuasiCompact ambientStruct
  isClosedImmersion_emb : AlgebraicGeometry.IsClosedImmersion emb
  nonzeroOnComponents_ker : NonzeroOnComponents emb.ker
  comp_eq : emb ≫ ambientStruct = p
  sncEmpty : CoordinatesDef2 ambientStruct ([] : List ambient.IdealSheafData)

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

instance instIsAffineAmbient (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.IsAffine D.ambient := D.isAffine_ambient

instance instSmoothAmbientStruct (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.Smooth D.ambientStruct := D.smooth_ambientStruct

instance instLocallyOfFiniteTypeAmbientStruct (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.LocallyOfFiniteType D.ambientStruct :=
  D.locallyOfFiniteType_ambientStruct

instance instQuasiCompactAmbientStruct (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.QuasiCompact D.ambientStruct := D.quasiCompact_ambientStruct

instance instIsClosedImmersionEmb (D : EmbeddingDatum k Y p) :
    AlgebraicGeometry.IsClosedImmersion D.emb := D.isClosedImmersion_emb

end EmbeddingDatum

def embeddingDatumOf {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (q : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (e : Y ⟶ A) [AlgebraicGeometry.IsClosedImmersion e]
    (hker : NonzeroOnComponents e.ker) (hcomp : e ≫ q = p)
    (hsnc : CoordinatesDef2 q ([] : List A.IdealSheafData)) :
    EmbeddingDatum k Y p where
  ambient := A
  ambientStruct := q
  emb := e
  isAffine_ambient := inferInstance
  smooth_ambientStruct := inferInstance
  locallyOfFiniteType_ambientStruct := inferInstance
  quasiCompact_ambientStruct := inferInstance
  isClosedImmersion_emb := inferInstance
  nonzeroOnComponents_ker := hker
  comp_eq := hcomp
  sncEmpty := hsnc

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem baseChangeEmb_condition (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    (baseChangeProj p K ≫ D.emb) ≫ D.ambientStruct =
      baseChangeStructMap p K ≫ specMapExt k K := by
  rw [Category.assoc, D.comp_eq]
  exact pullback.condition

def baseChangeEmb (D : EmbeddingDatum k Y p) (K : Type u) [Field K] [Algebra k K] :
    baseChange p K ⟶ baseChange D.ambientStruct K :=
  pullback.lift (baseChangeProj p K ≫ D.emb) (baseChangeStructMap p K)
    (baseChangeEmb_condition D K)

@[simp]
theorem baseChangeEmb_comp_baseChangeProj (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    D.baseChangeEmb K ≫ baseChangeProj D.ambientStruct K = baseChangeProj p K ≫ D.emb :=
  pullback.lift_fst _ _ _

@[simp]
theorem baseChangeEmb_comp_baseChangeStructMap (D : EmbeddingDatum k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    D.baseChangeEmb K ≫ baseChangeStructMap D.ambientStruct K = baseChangeStructMap p K :=
  pullback.lift_snd _ _ _

theorem isPullback_baseChangeEmb (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    IsPullback (D.baseChangeEmb K) (baseChangeProj p K) (baseChangeProj D.ambientStruct K)
      D.emb := by
  have norms_le_uniformBound : IsPullback (D.baseChangeEmb K ≫ baseChangeStructMap D.ambientStruct K)
      (baseChangeProj p K) (specMapExt k K) (D.emb ≫ D.ambientStruct) := by
    rw [baseChangeEmb_comp_baseChangeStructMap D K, D.comp_eq]
    exact (IsPullback.of_hasPullback p (specMapExt k K)).flip
  exact IsPullback.of_right norms_le_uniformBound (baseChangeEmb_comp_baseChangeProj D K)
    (IsPullback.of_hasPullback D.ambientStruct (specMapExt k K)).flip

theorem isClosedImmersion_baseChangeEmb (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.baseChangeEmb K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_baseChangeEmb D K).flip D.isClosedImmersion_emb

instance instIsClosedImmersionBaseChangeEmb (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.baseChangeEmb K) :=
  isClosedImmersion_baseChangeEmb D K

theorem isAffine_baseChangeAmbient (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsAffine (baseChange D.ambientStruct K) :=
  isAffine_baseChange D.ambientStruct K

theorem smooth_baseChangeAmbientStruct (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    AlgebraicGeometry.Smooth (baseChangeStructMap D.ambientStruct K) :=
  smooth_baseChangeStructMap D.ambientStruct K

theorem locallyOfFiniteType_baseChangeAmbientStruct (D : EmbeddingDatum k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructMap D.ambientStruct K) :=
  locallyOfFiniteType_baseChangeStructMap D.ambientStruct K

theorem quasiCompact_baseChangeAmbientStruct (D : EmbeddingDatum k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (baseChangeStructMap D.ambientStruct K) :=
  quasiCompact_baseChangeStructMap D.ambientStruct K

def baseChangeDatum (D : EmbeddingDatum k Y p) (K : Type u) [Field K] [CharZero K]
    [Algebra k K]
    (hker : NonzeroOnComponents (D.baseChangeEmb K).ker)
    (hsnc : CoordinatesDef2 (baseChangeStructMap D.ambientStruct K)
      ([] : List (baseChange D.ambientStruct K).IdealSheafData)) :
    EmbeddingDatum K (baseChange p K) (baseChangeStructMap p K) where
  ambient := baseChange D.ambientStruct K
  ambientStruct := baseChangeStructMap D.ambientStruct K
  emb := D.baseChangeEmb K
  isAffine_ambient := isAffine_baseChangeAmbient D K
  smooth_ambientStruct := smooth_baseChangeAmbientStruct D K
  locallyOfFiniteType_ambientStruct := locallyOfFiniteType_baseChangeAmbientStruct D K
  quasiCompact_ambientStruct := quasiCompact_baseChangeAmbientStruct D K
  isClosedImmersion_emb := isClosedImmersion_baseChangeEmb D K
  nonzeroOnComponents_ker := hker
  comp_eq := baseChangeEmb_comp_baseChangeStructMap D K
  sncEmpty := hsnc

end EmbeddingDatum

abbrev EmbeddedRule : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], EmbeddingDatum k Y p → BlowupSeq Y

abbrev EmbeddedSelection : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], EmbeddingDatum k Y p

def EmbeddedRule.toAffineRule (R : EmbeddedRule.{u}) (S : EmbeddedSelection.{u}) :
    AffineRule.{u} :=
  fun k _ _ Y p _ _ _ _ => R k Y p (S k Y p)

@[simp]
theorem EmbeddedRule.toAffineRule_apply (R : EmbeddedRule.{u}) (S : EmbeddedSelection.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    R.toAffineRule S k Y p = R k Y p (S k Y p) := rfl

def EmbeddedRule.HasProperCenters (R : EmbeddedRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y p) (i : ℕ),
    i < (R k Y p D).length → (R k Y p D).center i ≠ ⊤

def EmbeddedRule.IsSmoothAmbientCompatible (R : EmbeddedRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : EmbeddingDatum k Y p) (D' : EmbeddingDatum k Y' p')
    (φ : D'.ambient ⟶ D.ambient) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y),
    φ ≫ D.ambientStruct = D'.ambientStruct →
    IsPullback D'.emb ψ φ D.emb →
    IsPullbackSeq ψ (R k Y' p' D') (R k Y p D)

def EmbeddedRule.IsFieldExtCompatible (R : EmbeddedRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y p) (K : Type u) [Field K]
    [CharZero K] [Algebra k K] [AlgebraicGeometry.IsReduced (baseChange p K)]
    (hker : NonzeroOnComponents (D.baseChangeEmb K).ker)
    (hsnc : CoordinatesDef2 (baseChangeStructMap D.ambientStruct K)
      ([] : List (baseChange D.ambientStruct K).IdealSheafData)),
    haveI : AlgebraicGeometry.IsAffine (baseChange p K) := isAffine_baseChange p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructMap p K) :=
      locallyOfFiniteType_baseChangeStructMap p K
    haveI : AlgebraicGeometry.QuasiCompact (baseChangeStructMap p K) :=
      quasiCompact_baseChangeStructMap p K
    IsStrictPullbackSeq (baseChangeProj p K)
      (R K (baseChange p K) (baseChangeStructMap p K) (D.baseChangeDatum K hker hsnc))
      (R k Y p D)

end Hironaka

end
