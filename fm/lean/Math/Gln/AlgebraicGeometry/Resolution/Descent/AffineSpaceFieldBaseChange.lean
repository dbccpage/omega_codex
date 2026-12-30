import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPresentation
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.GoodChart
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem exists_baseChangeAffineSpaceIso (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : baseChange (affineSpaceIdxStruct k n) K ≅ affineSpaceIdx K n,
      e.hom ≫ affineSpaceIdxStruct K n = baseChangeStructMap (affineSpaceIdxStruct k n) K := by
  have h1 : IsPullback (baseChangeProj (affineSpaceIdxStruct k n) K)
      (baseChangeStructMap (affineSpaceIdxStruct k n) K) (affineSpaceIdxStruct k n)
      (specMapExt k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (specMapExt k K))
      (affineSpaceIdxStruct K n) (affineSpaceIdxStruct k n) (specMapExt k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (specMapExt k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def baseChangeAffineSpaceIso (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    baseChange (affineSpaceIdxStruct k n) K ≅ affineSpaceIdx K n :=
  (exists_baseChangeAffineSpaceIso k K n).choose

@[simp]
theorem baseChangeAffineSpaceIso_hom_comp_struct (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (baseChangeAffineSpaceIso k K n).hom ≫ affineSpaceIdxStruct K n =
      baseChangeStructMap (affineSpaceIdxStruct k n) K :=
  (exists_baseChangeAffineSpaceIso k K n).choose_spec

theorem baseChangeAffineSpaceIso_hom_comp_struct_assoc (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (baseChangeAffineSpaceIso k K n).hom ≫ affineSpaceIdxStruct K n ≫ g =
      baseChangeStructMap (affineSpaceIdxStruct k n) K ≫ g := by
  rw [← Category.assoc, baseChangeAffineSpaceIso_hom_comp_struct]

private theorem affineSpaceChart_baseChangeDatum_ambient_eq
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    (hker : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeEmb K)))
    (hsncK : CoordinatesDef2
      (baseChangeStructMap (affineSpaceChart hemb hsnc hsm k Y pY).ambientStruct K) []) :
    ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeDatum K hker hsncK).ambient =
      baseChange (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (hemb k Y pY).choose))) K :=
  rfl

def affineSpaceChartBaseChangeIso
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    (hker : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeEmb K)))
    (hsncK : CoordinatesDef2
      (baseChangeStructMap (affineSpaceChart hemb hsnc hsm k Y pY).ambientStruct K) []) :
    ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeDatum K hker hsncK).ambient ≅
      affineSpaceIdx K (ULift.{u, 0} (Fin (hemb k Y pY).choose)) :=
  eqToIso (affineSpaceChart_baseChangeDatum_ambient_eq hemb hsnc hsm k K Y pY hker hsncK) ≪≫
    baseChangeAffineSpaceIso k K (ULift.{u, 0} (Fin (hemb k Y pY).choose))

private theorem affineSpaceChartBaseChangeIso_hom_comp
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    (hker : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeEmb K)))
    (hsncK : CoordinatesDef2
      (baseChangeStructMap (affineSpaceChart hemb hsnc hsm k Y pY).ambientStruct K) []) :
    (affineSpaceChartBaseChangeIso hemb hsnc hsm k K Y pY hker hsncK).hom ≫
        affineSpaceIdxStruct K (ULift.{u, 0} (Fin (hemb k Y pY).choose)) =
      ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeDatum K hker hsncK).ambientStruct := by
  have h2 : (baseChangeAffineSpaceIso k K (ULift.{u, 0} (Fin (hemb k Y pY).choose))).hom ≫
      affineSpaceIdxStruct K (ULift.{u, 0} (Fin (hemb k Y pY).choose)) =
      ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeDatum K hker hsncK).ambientStruct :=
    baseChangeAffineSpaceIso_hom_comp_struct k K _
  have h3 : (𝟙 (baseChange (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (hemb k Y pY).choose))) K) ≫
        (baseChangeAffineSpaceIso k K (ULift.{u, 0} (Fin (hemb k Y pY).choose))).hom) ≫
      affineSpaceIdxStruct K (ULift.{u, 0} (Fin (hemb k Y pY).choose)) =
      ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeDatum K hker hsncK).ambientStruct := by
    rw [Category.id_comp]
    exact h2
  exact h3

def affineSpaceChartBaseChangePresentation
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    (hker : NonzeroOnComponents
      (Scheme.Hom.ker ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeEmb K)))
    (hsncK : CoordinatesDef2
      (baseChangeStructMap (affineSpaceChart hemb hsnc hsm k Y pY).ambientStruct K) []) :
    EmbeddingPresentation
      ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeDatum K hker hsncK) :=
  presentationOfAmbientIso hsm
    ((affineSpaceChart hemb hsnc hsm k Y pY).baseChangeDatum K hker hsncK)
    (hemb k Y pY).choose
    (affineSpaceChartBaseChangeIso hemb hsnc hsm k K Y pY hker hsncK)
    (affineSpaceChartBaseChangeIso_hom_comp hemb hsnc hsm k K Y pY hker hsncK)

end Hironaka

end
