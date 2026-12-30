import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace Hironaka

noncomputable section

def exceptionalIdeal {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    X'.IdealSheafData :=
  Z.comap f

theorem exceptionalIdeal_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    exceptionalIdeal f Z = Z.comap f := rfl

def strictTransformOpens {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    ((J.comap f).subscheme).Opens :=
  (J.comap f).subschemeι ⁻¹ᵁ (Z.comap f).support.compl

theorem strictTransformOpens_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    strictTransformOpens f Z J =
      (J.comap f).subschemeι ⁻¹ᵁ (Z.comap f).support.compl := rfl

def strictTransformImmersion {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    (strictTransformOpens f Z J).toScheme ⟶ X' :=
  (strictTransformOpens f Z J).ι ≫ (J.comap f).subschemeι

theorem strictTransformImmersion_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    strictTransformImmersion f Z J =
      (strictTransformOpens f Z J).ι ≫ (J.comap f).subschemeι := rfl

def strictTransform {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    X'.IdealSheafData :=
  (strictTransformImmersion f Z J).ker

theorem strictTransform_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    strictTransform f Z J = (strictTransformImmersion f Z J).ker := rfl

def markedImageIdeal {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  (I.subschemeι ≫ f).ker

theorem markedImageIdeal_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    markedImageIdeal f I = (I.subschemeι ≫ f).ker := rfl

private theorem lift_comp {X Y Z : Scheme.{u}} (f : X ⟶ Z) [IsClosedImmersion f] (g : Y ⟶ Z)
    (h : Scheme.Hom.ker f ≤ Scheme.Hom.ker g) : IsClosedImmersion.lift f g h ≫ f = g := by
  simp

private theorem ker_le_ker_pullbackFst {X Y W Z : Scheme.{u}} (f : X ⟶ Y) [Mono f] (g : Z ⟶ Y)
    (ι : W ⟶ X) (m : Z ⟶ W) (hfac : m ≫ ι ≫ f = g) :
    Scheme.Hom.ker ι ≤ Scheme.Hom.ker (pullback.fst f g) := by
  have hu : pullback.snd f g ≫ m ≫ ι = pullback.fst f g := by
    rw [← cancel_mono f]
    simp only [Category.assoc]
    rw [hfac, pullback.condition]
  rw [← hu]
  exact le_trans (Scheme.Hom.le_ker_comp m ι)
    (Scheme.Hom.le_ker_comp (pullback.snd f g) (m ≫ ι))

theorem markedSeq_comap_ker_subschemeι_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le I f) ?_
  have hle : Scheme.Hom.ker (I.subschemeι ≫ f) ≤ Scheme.Hom.ker (I.map f).subschemeι :=
    le_of_eq (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp,
        Scheme.IdealSheafData.ker_subschemeι])
  have hcomap : (I.map f).comap f =
      Scheme.Hom.ker (pullback.fst f (I.map f).subschemeι) := rfl
  rw [hcomap]
  refine le_trans (le_of_eq (Scheme.IdealSheafData.ker_subschemeι I).symm) ?_
  exact ker_le_ker_pullbackFst f (I.map f).subschemeι I.subschemeι
    (IsClosedImmersion.lift (I.subschemeι ≫ f) (I.map f).subschemeι hle)
    (lift_comp (I.subschemeι ≫ f) (I.map f).subschemeι hle)

theorem comap_markedImageIdeal {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (I : X.IdealSheafData) : (markedImageIdeal f I).comap f = I :=
  markedSeq_comap_ker_subschemeι_comp f I

def IsControlledTransform {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) : Prop :=
  exceptionalIdeal f Z * J' = J.comap f

theorem isControlledTransform_iff {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) :
    IsControlledTransform f Z J J' ↔ exceptionalIdeal f Z * J' = J.comap f := Iff.rfl

theorem comap_le_strictTransform {X X₁ : Scheme.{u}} (p : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    D.comap p ≤ strictTransform p Z D := by
  rw [strictTransform_eq, strictTransformImmersion_eq]
  have h := Scheme.Hom.le_ker_comp (strictTransformOpens p Z D).ι (D.comap p).subschemeι
  rwa [Scheme.IdealSheafData.ker_subschemeι] at h

private theorem ideal_le_ideal_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := h U

private theorem eq_zero_of_isUnit_mul_eq_zero {R : Type u} [CommRing R] {v t : R}
    (hv : IsUnit v) (h : v * t = 0) : t = 0 := by
  obtain ⟨u, rfl⟩ := hv
  have h1 : (↑u⁻¹ : R) * ((u : R) * t) = 0 := by rw [h, mul_zero]
  rwa [← mul_assoc, Units.inv_mul, one_mul] at h1

private theorem eq_zero_of_germ_eq_zero {X : Scheme.{u}} (V : X.Opens) (s : Γ(X, V))
    (hs : ∀ (w : ↥X) (hw : w ∈ V), (X.presheaf.germ V w hw).hom s = 0) : s = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf V s 0 ?_
  intro w hw
  rw [map_zero]
  exact hs w hw

private theorem isUnit_germ_of_mem_basicOpen {X : Scheme.{u}} {V : X.Opens}
    (a : Γ(X, V)) (y : ↥X) (hy : y ∈ V) (h : y ∈ X.basicOpen a) :
    IsUnit ((X.presheaf.germ V y hy).hom a) :=
  (X.mem_basicOpen a y hy).mp h

private theorem exists_mem_ideal_and_mem_basicOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (y : ↥X) (hy : y ∈ U.1) (hI : y ∉ I.support) :
    ∃ a ∈ I.ideal U, y ∈ X.basicOpen a := by
  by_contra hcon
  push Not at hcon
  refine hI ((Scheme.IdealSheafData.mem_support_iff_of_mem hy).mpr ?_)
  rw [Scheme.mem_zeroLocus_iff]
  intro f hf
  exact hcon f hf

private theorem germ_app {X W : Scheme.{u}} (f : W ⟶ X) (U : X.Opens) (x : Γ(X, U))
    (w : ↥W) (hw : w ∈ f ⁻¹ᵁ U) :
    (W.presheaf.germ (f ⁻¹ᵁ U) w hw).hom ((f.app U).hom x)
      = (f.stalkMap w).hom ((X.presheaf.germ U (f.base w) hw).hom x) := by
  have h := Scheme.Hom.germ_stalkMap f U w hw
  have h3 : (Scheme.Hom.app f U ≫ W.presheaf.germ (f ⁻¹ᵁ U) w hw).hom x
      = (X.presheaf.germ U (f.base w) hw ≫ Scheme.Hom.stalkMap f w).hom x := by
    rw [h]
  exact h3

private theorem mul_mem_ideal_mul {X : Scheme.{u}} (I J : X.IdealSheafData)
    (U : X.affineOpens) {a x : Γ(X, U.1)} (ha : a ∈ I.ideal U) (hx : x ∈ J.ideal U) :
    a * x ∈ (I * J).ideal U := by
  have h5 : (I * J).ideal U = I.ideal U * J.ideal U := by
    rw [Scheme.IdealSheafData.ideal_mul]
    rfl
  rw [h5]
  exact Ideal.mul_mem_mul ha hx

private theorem le_ker_comp_of_mul_le_ker {X S : Scheme.{u}} (ι : S ⟶ X) (W : S.Opens)
    (Z' J : X.IdealSheafData) (h : Z' * J ≤ Scheme.Hom.ker ι)
    (hW : ∀ w : ↥(W.toScheme), (W.ι ≫ ι).base w ∉ Z'.support) :
    J ≤ Scheme.Hom.ker (W.ι ≫ ι) := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  rw [RingHom.mem_ker]
  refine eq_zero_of_germ_eq_zero ((W.ι ≫ ι) ⁻¹ᵁ U.1) _ ?_
  intro w hw
  obtain ⟨a, haI, hab⟩ :=
    exists_mem_ideal_and_mem_basicOpen Z' U ((W.ι ≫ ι).base w) hw (hW w)
  have hmul : a * x ∈ (Z' * J).ideal U := mul_mem_ideal_mul Z' J U haI hx
  have hax : a * x ∈ (Scheme.Hom.ker ι).ideal U := ideal_le_ideal_of_le h U hmul
  have h0' : a * x ∈ RingHom.ker (((W.ι ≫ ι).app U.1).hom) :=
    Scheme.IdealSheafData.ideal_ofIdeals_le _ U
      (ideal_le_ideal_of_le (Scheme.Hom.le_ker_comp W.ι ι) U hax)
  have h0 : ((W.ι ≫ ι).app U.1).hom (a * x) = 0 := RingHom.mem_ker.mp h0'
  have h2 : ((W.ι ≫ ι).stalkMap w).hom
      ((X.presheaf.germ U.1 ((W.ι ≫ ι).base w) hw).hom (a * x)) = 0 := by
    rw [← germ_app (W.ι ≫ ι) U.1 (a * x) w hw, h0, map_zero]
  rw [map_mul, map_mul] at h2
  rw [germ_app (W.ι ≫ ι) U.1 x w hw]
  refine eq_zero_of_isUnit_mul_eq_zero ?_ h2
  exact IsUnit.map ((W.ι ≫ ι).stalkMap w).hom
    (isUnit_germ_of_mem_basicOpen a ((W.ι ≫ ι).base w) hw hab)

theorem le_strictTransform_of_exceptionalIdeal_mul_le {X X₁ : Scheme.{u}} (p : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (J : X₁.IdealSheafData)
    (h : exceptionalIdeal p Z * J ≤ D.comap p) :
    J ≤ strictTransform p Z D := by
  rw [exceptionalIdeal_eq] at h
  rw [strictTransform_eq, strictTransformImmersion_eq, strictTransformOpens_eq]
  refine le_ker_comp_of_mul_le_ker (D.comap p).subschemeι
    ((TopologicalSpace.Opens.map (D.comap p).subschemeι.base).obj (Z.comap p).support.compl)
    (Z.comap p) J ?_ ?_
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    exact h
  · intro w
    exact w.2

theorem le_strictTransform_of_isControlledTransform {X X₁ : Scheme.{u}} (p : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (J : X₁.IdealSheafData)
    (h : IsControlledTransform p Z D J) :
    J ≤ strictTransform p Z D :=
  le_strictTransform_of_exceptionalIdeal_mul_le p Z D J
    (le_of_eq ((isControlledTransform_iff p Z D J).mp h))

end

end Hironaka
