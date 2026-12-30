import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.AffineBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupAffineUniversal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCartier
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.ReesGrading
import Gln.AlgebraicGeometry.Resolution.Charts.ChartSubst
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Statement

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

universe u

def liftFinset (m : ℕ) (S : Finset (Fin m)) : Finset (ULift.{u} (Fin m)) :=
  S.map ⟨fun j => (ULift.up j : ULift.{u} (Fin m)), fun _ _ h => congrArg ULift.down h⟩

@[simp] theorem mem_liftFinset {m : ℕ} (S : Finset (Fin m)) (x : ULift.{u} (Fin m)) :
    x ∈ liftFinset.{u} m S ↔ x.down ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.down, h, rfl⟩

theorem up_mem_liftFinset_iff {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ liftFinset.{u} m S ↔ j ∈ S :=
  mem_liftFinset S _

theorem up_mem_liftFinset {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ liftFinset.{u} m S :=
  (mem_liftFinset S _).mpr hj

theorem down_mem_of_mem_liftFinset {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ liftFinset.{u} m S) : x.down ∈ S :=
  (mem_liftFinset S x).mp hx

abbrev coordIdealOf (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  coordIdeal k (liftFinset.{u} m S)

def affineSpaceSpecIso (k : Type u) [Field k] (m : ℕ) :
    affineSpaceOver k m ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)

private theorem comp_appTop_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) : (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

private theorem appTop_specMap_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x)
      = (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso S).hom]
    simp [Scheme.ΓSpecIso_naturality]
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom x
      = (f ≫ (Scheme.ΓSpecIso S).inv).hom x := by rw [h]
  exact h2

private theorem specIso_inv_appTop_coord (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affineSpaceSpecIso k m).inv.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) j)
      = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j) := by
  apply AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord

private theorem specIso_hom_appTop_X (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affineSpaceSpecIso k m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j))
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  rw [← specIso_inv_appTop_coord k m j, ← comp_appTop_apply, Iso.hom_inv_id]
  simp

private theorem specIso_inv_comp_struct (k : Type u) [Field k] (m : ℕ) :
    (affineSpaceSpecIso k m).inv ≫ affineSpaceStruct k m
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
  simp [affineSpaceSpecIso, affineSpaceStruct]

abbrev modelBlowup (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) : Scheme.{u} :=
  affineBlowup (coordIdealOf k m S)

def modelBlowupMap (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    modelBlowup k m S ⟶ affineSpaceOver k m :=
  AffineBlowup.toSpec (coordIdealOf k m S) ≫ (affineSpaceSpecIso k m).inv

private theorem comap_specIdealSheaf_eq (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (specIdealSheaf (coordIdealOf k m S)).comap (affineSpaceSpecIso k m).hom
      = coordSubspaceIdeal k m S := by
  have : IsAffine (affineSpaceOver k m) := inferInstance
  have hset : ((affineSpaceSpecIso k m).hom.appTop.hom) ''
      (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom) ''
        ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(liftFinset.{u} m S) : Set (ULift.{u} (Fin m)))))
      = (fun i => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (↑S : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j.down, Finset.mem_coe.mpr (down_mem_of_mem_liftFinset (Finset.mem_coe.mp hj)),
        (specIso_hom_appTop_X k m j).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X (ULift.up i)),
        ⟨MvPolynomial.X (ULift.up i),
          ⟨ULift.up i, Finset.mem_coe.mpr (up_mem_liftFinset (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩,
        ?_⟩
      exact specIso_hom_appTop_X k m (ULift.up i)
  have hI : (coordIdealOf k m S : Ideal (MvPolynomial (ULift.{u} (Fin m)) k))
      = Ideal.span ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(liftFinset.{u} m S) : Set (ULift.{u} (Fin m)))) :=
    coordIdeal_eq_span k (liftFinset.{u} m S)
  rw [specIdealSheaf_eq, Scheme.IdealSheafData.comap_ofIdealTop_res, coordSubspaceIdeal_eq, hI,
    Ideal.map_span, Ideal.map_span, hset]

theorem isBlowup_modelBlowupMap (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    IsBlowup (modelBlowupMap k m S) (coordSubspaceIdeal k m S) := by
  rw [← comap_specIdealSheaf_eq k m S]
  exact (isBlowup_affineBlowup_toSpec (coordIdealOf k m S)).of_isoBase
    (affineSpaceSpecIso k m).symm

abbrev coordGenOf (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    ↥(coordIdealOf k m S) :=
  coordGen k (liftFinset.{u} m S) (ULift.up s) (up_mem_liftFinset hs)

abbrev chartRing (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :=
  HomogeneousLocalization.Away (reesGrading (coordIdealOf k m S))
    (reesGen (coordIdealOf k m S) (coordGenOf k m S s hs))

def chartRingEquiv (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    chartRing k m S s hs ≃+* MvPolynomial (ULift.{u} (Fin m)) k :=
  @chartEquiv k _ (ULift.{u} (Fin m)) (Classical.decEq _) (liftFinset.{u} m S) (ULift.up s)
    (up_mem_liftFinset hs)

def chartRingCatIso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CommRingCat.of (chartRing k m S s hs) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) :=
  (chartRingEquiv k m S s hs).toCommRingCatIso

def chartSpecIso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (chartRing k m S s hs)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) where
  hom := Spec.map (chartRingCatIso k m S s hs).inv
  inv := Spec.map (chartRingCatIso k m S s hs).hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def chartIso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (chartRing k m S s hs)) ≅ affineSpaceOver k m :=
  chartSpecIso k m S s hs ≪≫ (affineSpaceSpecIso k m).symm

def modelBlowupChart (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ S) :
    Spec (CommRingCat.of (chartRing k m S s hs)) ⟶ modelBlowup k m S :=
  affineBlowupChart (coordIdealOf k m S) (coordGenOf k m S s hs)

instance instIsOpenImmersionModelBlowupChart (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (hs : s ∈ S) : IsOpenImmersion (modelBlowupChart k m S s hs) :=
  instIsOpenImmersionAffineBlowupChart (coordIdealOf k m S) (coordGenOf k m S s hs)

private def substAlgHom (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  @chartSubst k _ (ULift.{u} (Fin m)) (Classical.decEq _) (liftFinset.{u} m S) (ULift.up s)

private theorem specMap_substAlgHom_comp_specIso_inv (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    Spec.map (CommRingCat.ofHom (substAlgHom k m S s).toRingHom)
        ≫ (affineSpaceSpecIso k m).inv
      = (affineSpaceSpecIso k m).inv ≫ substMap k m S s := by
  refine AffineSpace.hom_ext ?_ ?_
  · show (Spec.map (CommRingCat.ofHom (substAlgHom k m S s).toRingHom)
          ≫ (affineSpaceSpecIso k m).inv) ≫ affineSpaceStruct k m
      = ((affineSpaceSpecIso k m).inv ≫ substMap k m S s) ≫ affineSpaceStruct k m
    rw [Category.assoc, Category.assoc, substMap_comp_struct, specIso_inv_comp_struct,
      ← Spec.map_comp]
    congr 1
    ext r
    simp [substAlgHom]
  · intro i
    show (Spec.map (CommRingCat.ofHom (substAlgHom k m S s).toRingHom)
          ≫ (affineSpaceSpecIso k m).inv).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = ((affineSpaceSpecIso k m).inv ≫ substMap k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
    rw [comp_appTop_apply, comp_appTop_apply, specIso_inv_appTop_coord,
      appTop_specMap_ΓSpecIso_inv, substMap_appTop_coord]
    by_cases hc : i.down ∈ S ∧ i.down ≠ s
    · rw [if_pos hc, map_mul, specIso_inv_appTop_coord, specIso_inv_appTop_coord]
      simp [substAlgHom, ULift.ext_iff, hc.1, hc.2]
    · rw [if_neg hc, specIso_inv_appTop_coord]
      simp [substAlgHom, ULift.ext_iff, hc]

theorem modelBlowupChart_comp_modelBlowupMap (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    modelBlowupChart k m S s hs ≫ modelBlowupMap k m S =
      (chartIso k m S s hs).hom ≫ substMap k m S s := by
  have hcomp : (chartRingEquiv k m S s hs).symm.toRingHom.comp
      (substAlgHom k m S s).toRingHom
      = chartRingHom (coordIdealOf k m S) (coordGenOf k m S s hs) :=
    @chartEquiv_symm_comp_chartSubst k _ (ULift.{u} (Fin m)) (Classical.decEq _)
      (liftFinset.{u} m S) (ULift.up s) (up_mem_liftFinset hs)
  have hring : CommRingCat.ofHom (chartRingHom (coordIdealOf k m S) (coordGenOf k m S s hs))
      = CommRingCat.ofHom (substAlgHom k m S s).toRingHom ≫
        CommRingCat.ofHom (chartRingEquiv k m S s hs).symm.toRingHom := by
    rw [← hcomp]
    rfl
  show affineBlowupChart (coordIdealOf k m S) (coordGenOf k m S s hs) ≫
      (AffineBlowup.toSpec (coordIdealOf k m S) ≫ (affineSpaceSpecIso k m).inv)
    = (chartIso k m S s hs).hom ≫ substMap k m S s
  rw [← Category.assoc, affineBlowupChart_comp_toSpec, algebraMap_chart_eq, hring,
    Spec.map_comp, Category.assoc, specMap_substAlgHom_comp_specIso_inv k m S s, ← Category.assoc]
  rfl

theorem iSup_opensRange_modelBlowupChart (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (⨆ i : ↥S, Scheme.Hom.opensRange (modelBlowupChart k m S i.1 i.2))
      = (⊤ : (modelBlowup k m S).Opens) := by
  refine le_antisymm le_top ?_
  rw [← iSup_opensRange_affineBlowupChart_coordGen k (liftFinset.{u} m S)]
  refine iSup_le fun j => ?_
  refine le_iSup_of_le ⟨j.1.down, down_mem_of_mem_liftFinset j.2⟩ ?_
  exact le_rfl

end Hironaka

end
