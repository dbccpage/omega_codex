import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.LocalConstCodimTransport
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceOrigin
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Descent.GoodChart
import Gln.AlgebraicGeometry.Resolution.Descent.LinearEmbeddings
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem affineSpaceReindex_hom_inv_id {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e.symm : m → n) S ≫ AffineSpace.reindex (e : n → m) S =
      𝟙 (AffineSpace n S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

private theorem affineSpaceReindex_inv_hom_id {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e : n → m) S ≫ AffineSpace.reindex (e.symm : m → n) S =
      𝟙 (AffineSpace m S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

def affineSpaceReindexIso {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace n S ≅ AffineSpace m S where
  hom := AffineSpace.reindex (e.symm : m → n) S
  inv := AffineSpace.reindex (e : n → m) S
  hom_inv_id := affineSpaceReindex_hom_inv_id e S
  inv_hom_id := affineSpaceReindex_inv_hom_id e S

@[simp]
theorem affineSpaceReindexIso_hom {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affineSpaceReindexIso e S).hom = AffineSpace.reindex (e.symm : m → n) S := rfl

@[simp]
theorem affineSpaceReindexIso_inv {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affineSpaceReindexIso e S).inv = AffineSpace.reindex (e : n → m) S := rfl

theorem affineSpaceReindexIso_hom_comp_over {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affineSpaceReindexIso e S).hom ≫ (AffineSpace m S ↘ S) = (AffineSpace n S ↘ S) := by
  simp [affineSpaceReindexIso, AffineSpace.reindex]

theorem affineSpaceReindexIso_hom_comp_over_assoc {n m : Type u} (e : n ≃ m) (S : Scheme.{u})
    {Z : Scheme.{u}} (g : S ⟶ Z) :
    (affineSpaceReindexIso e S).hom ≫ (AffineSpace m S ↘ S) ≫ g = (AffineSpace n S ↘ S) ≫ g := by
  rw [← Category.assoc, affineSpaceReindexIso_hom_comp_over]

theorem affineSpaceReindexIso_hom_comp_struct (k : Type u) [Field k] {n m : Type u} (e : n ≃ m) :
    (affineSpaceReindexIso e (Spec (CommRingCat.of k))).hom ≫ affineSpaceIdxStruct k m =
      affineSpaceIdxStruct k n := by
  exact affineSpaceReindexIso_hom_comp_over e (Spec (CommRingCat.of k))

theorem affineSpaceReindexIso_hom_comp_struct_assoc (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) {Z : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ Z) :
    (affineSpaceReindexIso e (Spec (CommRingCat.of k))).hom ≫ affineSpaceIdxStruct k m ≫ g =
      affineSpaceIdxStruct k n ≫ g := by
  rw [← Category.assoc, affineSpaceReindexIso_hom_comp_struct]

def sumOneEquiv (n : ℕ) : ULift.{u, 0} (Fin n ⊕ Fin 1) ≃ ULift.{u, 0} (Fin (n + 1)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

def toAffineOfAmbientIso {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient ≅ affineSpaceIdx k (ULift.{u, 0} (Fin n))) :
    G.ambient ⟶ affineSpaceIdx k (ULift.{u, 0} (Fin (n + 1))) :=
  φ.hom ≫ linEmbLeft k n 1 ≫
    (affineSpaceReindexIso (sumOneEquiv.{u} n) (Spec (CommRingCat.of k))).hom

theorem isClosedImmersion_toAffineOfAmbientIso {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient ≅ affineSpaceIdx k (ULift.{u, 0} (Fin n))) :
    AlgebraicGeometry.IsClosedImmersion (toAffineOfAmbientIso G n φ) := by
  have h : AlgebraicGeometry.IsClosedImmersion
      (φ.hom ≫ linEmbLeft k n 1 ≫
        (affineSpaceReindexIso (sumOneEquiv.{u} n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  exact h

theorem toAffineOfAmbientIso_comp {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient ≅ affineSpaceIdx k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) = G.ambientStruct) :
    toAffineOfAmbientIso G n φ ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin (n + 1))) =
      G.ambientStruct := by
  have h : toAffineOfAmbientIso G n φ =
      φ.hom ≫ linEmbLeft k n 1 ≫
        (affineSpaceReindexIso (sumOneEquiv.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h]
  simp only [Category.assoc]
  rw [affineSpaceReindexIso_hom_comp_struct, linEmbLeft_comp_struct, hφ]

theorem locallyConstCodim_toAffineOfAmbientIso (hsm : AffineSpaceIsSmooth.{u}) {k : Type u}
    [Field k] [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient ≅ affineSpaceIdx k (ULift.{u, 0} (Fin n))) :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (n + 1))))
      (toAffineOfAmbientIso G n φ) 1 := by
  have h1 : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin n ⊕ Fin 1)))
      (linEmbLeft k n 1) 1 := locallyConstCodim_linEmbLeft hsm k n 1
  have h2 : LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (n + 1))))
      (linEmbLeft k n 1 ≫
        (affineSpaceReindexIso (sumOneEquiv.{u} n) (Spec (CommRingCat.of k))).hom) 1 :=
    h1.compIsoTarget (affineSpaceReindexIso (sumOneEquiv.{u} n) (Spec (CommRingCat.of k)))
      (affineSpaceIdxStruct k (ULift.{u, 0} (Fin (n + 1))))
      (affineSpaceReindexIso_hom_comp_struct k (sumOneEquiv.{u} n))
  have hdef : toAffineOfAmbientIso G n φ =
      φ.hom ≫ linEmbLeft k n 1 ≫
        (affineSpaceReindexIso (sumOneEquiv.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [hdef]
  exact h2.isoComp φ

def presentationOfAmbientIso (hsm : AffineSpaceIsSmooth.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient ≅ affineSpaceIdx k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ affineSpaceIdxStruct k (ULift.{u, 0} (Fin n)) = G.ambientStruct) :
    EmbeddingPresentation G where
  codimBound := 1
  dim := n + 1
  toAffine := toAffineOfAmbientIso G n φ
  one_le_codimBound := le_rfl
  one_le_dim := Nat.succ_le_succ (Nat.zero_le n)
  isClosedImmersion_toAffine := isClosedImmersion_toAffineOfAmbientIso G n φ
  toAffine_comp := toAffineOfAmbientIso_comp G n φ hφ
  locallyConstCodim := locallyConstCodim_toAffineOfAmbientIso hsm G n φ

def affineSpaceChartPresentation (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY] :
    EmbeddingPresentation (affineSpaceChart hemb hsnc hsm k Y pY) :=
  presentationOfAmbientIso hsm (affineSpaceChart hemb hsnc hsm k Y pY) ((hemb k Y pY).choose)
    (Iso.refl _) (by exact Category.id_comp _)

end Hironaka

end
