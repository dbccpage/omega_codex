import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

abbrev affineIdxSpecIso (k : Type u) [Field k] (v : Type u) :
    affineSpaceIdx k v ≅ Spec (CommRingCat.of (MvPolynomial v k)) :=
  AffineSpace.SpecIso v (CommRingCat.of k)

def mvPolyGammaHom (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k →+* Γ(affineSpaceIdx k v, ⊤) :=
  ((affineIdxSpecIso k v).hom.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv).hom

def mvPolyGammaInvHom (k : Type u) [Field k] (v : Type u) :
    Γ(affineSpaceIdx k v, ⊤) →+* MvPolynomial v k :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom).hom.comp
    ((affineIdxSpecIso k v).inv.appTop).hom

private theorem appTop_inv_hom_apply {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
  simp

private theorem appTop_hom_inv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

private theorem mvPolyGammaHom_apply' (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    mvPolyGammaHom k v p =
      (affineIdxSpecIso k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

private theorem mvPolyGammaInvHom_apply' (k : Type u) [Field k] (v : Type u)
    (s : Γ(affineSpaceIdx k v, ⊤)) :
    mvPolyGammaInvHom k v s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affineIdxSpecIso k v).inv.appTop s) := rfl

theorem mvPolyGamma_left_inv (k : Type u) [Field k] (v : Type u) :
    Function.LeftInverse ⇑(mvPolyGammaInvHom k v) ⇑(mvPolyGammaHom k v) := by
  intro p
  rw [mvPolyGammaHom_apply', mvPolyGammaInvHom_apply', appTop_inv_hom_apply]
  simp

theorem mvPolyGamma_right_inv (k : Type u) [Field k] (v : Type u) :
    Function.RightInverse ⇑(mvPolyGammaInvHom k v) ⇑(mvPolyGammaHom k v) := by
  intro s
  rw [mvPolyGammaInvHom_apply', mvPolyGammaHom_apply', Iso.hom_inv_id_apply,
    appTop_hom_inv_apply]

def mvPolyGamma (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k ≃+* Γ(affineSpaceIdx k v, ⊤) where
  toFun := mvPolyGammaHom k v
  invFun := mvPolyGammaInvHom k v
  left_inv := mvPolyGamma_left_inv k v
  right_inv := mvPolyGamma_right_inv k v
  map_mul' := map_mul (mvPolyGammaHom k v)
  map_add' := map_add (mvPolyGammaHom k v)

theorem mvPolyGamma_apply (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    mvPolyGamma k v p =
      (affineIdxSpecIso k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

theorem mvPolyGamma_symm_apply (k : Type u) [Field k] (v : Type u)
    (s : Γ(affineSpaceIdx k v, ⊤)) :
    (mvPolyGamma k v).symm s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affineIdxSpecIso k v).inv.appTop s) := rfl

private theorem specIso_inv_appTop_coord (k : Type u) [Field k] (v : Type u) (i : v) :
    (affineIdxSpecIso k v).inv.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.X i) := by
  rw [AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord]

@[simp]
theorem mvPolyGamma_X (k : Type u) [Field k] (v : Type u) (i : v) :
    mvPolyGamma k v (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [mvPolyGamma_apply, ← specIso_inv_appTop_coord k v i, appTop_hom_inv_apply]

@[simp]
theorem mvPolyGamma_symm_coord (k : Type u) [Field k] (v : Type u) (i : v) :
    (mvPolyGamma k v).symm (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      MvPolynomial.X i := by
  rw [← mvPolyGamma_X k v i, RingEquiv.symm_apply_apply]

theorem mvPolyGamma_C (k : Type u) [Field k] (v : Type u) (c : k) :
    mvPolyGamma k v (MvPolynomial.C c) =
      (affineSpaceIdxStruct k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  rw [mvPolyGamma_apply]
  have h2 : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : (affineIdxSpecIso k v).inv.appTop
      ((affineSpaceIdxStruct k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
    rw [← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
    simp
  rw [← key, appTop_hom_inv_apply]

theorem mvPolyGamma_basicOpen (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    (affineSpaceIdx k v).basicOpen (mvPolyGamma k v p) =
      (affineIdxSpecIso k v).hom ⁻¹ᵁ
        (Spec (CommRingCat.of (MvPolynomial v k))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := by
  rw [mvPolyGamma_apply, Scheme.preimage_basicOpen]
  rfl

theorem mvPolyGamma_basicOpen_primeSpectrum (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    (affineSpaceIdx k v).basicOpen (mvPolyGamma k v p) =
      (affineIdxSpecIso k v).hom ⁻¹ᵁ
        (PrimeSpectrum.basicOpen p : Opens (PrimeSpectrum (MvPolynomial v k))) := by
  rw [mvPolyGamma_basicOpen, basicOpen_eq_of_affine]

end Hironaka

end
