import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

def OrderBaseChangeStable (T : MarkedTriple.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base))
    (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
    (MarkedTriple.mk T.base B pB IB T.mult EB).Valid →
    b ≫ T.structMap = pB →
    ∀ (Q : Scheme.{u}) (q : Q ⟶ B) (p : Q ⟶ Y), IsPullback q p b g →
    ∀ (A : B.IdealSheafData) (y : ↥Q),
      orderAt (A.comap q) y = orderAt A (q.base y)

theorem orderBaseChangeStable_of_smooth (T : MarkedTriple.{u}) (_hT : T.Valid)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] :
    OrderBaseChangeStable T g := by
  intro B b pB IB EB hB hcomm Q q p hpb A y
  have : CharZero T.base := hB.charZero
  have : AlgebraicGeometry.Smooth pB := hB.smooth
  have : AlgebraicGeometry.Smooth q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Smooth) hpb.flip inferInstance
  exact orderAt_comap T.base pB q A y

theorem orderBaseChangeStable_baseChange (hG : GeomInputs.{u}) (T : MarkedTriple.{u})
    (_hT : T.Valid) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    OrderBaseChangeStable T (pullback.fst T.structMap (specMapField T.base L f)) := by
  intro B b pB IB EB hB hcomm Q q p hpb A y
  have norms_le_uniformBound : IsPullback q (p ≫ pullback.snd T.structMap (specMapField T.base L f)) pB
      (specMapField T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.structMap (specMapField T.base L f))
  have he : norms_le_uniformBound.isoPullback.hom ≫ pullback.fst pB (specMapField T.base L f) = q :=
    norms_le_uniformBound.isoPullback_hom_fst
  have : IsOpenImmersion norms_le_uniformBound.isoPullback.hom := inferInstance
  have hkey := hG.orderAt_baseChange (MarkedTriple.mk T.base B pB IB T.mult EB) hB L f A
      (norms_le_uniformBound.isoPullback.hom.base y)
  have hq : (pullback.fst pB (specMapField T.base L f)).base (norms_le_uniformBound.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc orderAt (A.comap q) y
      = orderAt (A.comap (norms_le_uniformBound.isoPullback.hom ≫
          pullback.fst pB (specMapField T.base L f))) y := by
        rw [he]
    _ = orderAt ((A.comap (pullback.fst pB (specMapField T.base L f))).comap
          norms_le_uniformBound.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = orderAt (A.comap (pullback.fst pB (specMapField T.base L f)))
          (norms_le_uniformBound.isoPullback.hom.base y) :=
        orderAt_comap_of_isOpenImmersion _ _ y
    _ = orderAt A ((pullback.fst pB (specMapField T.base L f)).base
          (norms_le_uniformBound.isoPullback.hom.base y)) := hkey
    _ = orderAt A (q.base y) := by rw [hq]

end Hironaka

end
