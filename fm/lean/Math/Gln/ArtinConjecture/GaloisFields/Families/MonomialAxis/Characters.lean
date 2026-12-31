import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.CosetRepresentatives
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

variable {B : Base} {D : Datum B} (A : F0 D)

def axisCharacterValue (y : AbsGaloisRat) : DworkFamily.St.Ql B.p := (A.ψ y).val 0 0

theorem psi_mul {y z : AbsGaloisRat} (hy : y ∈ Gal (D.kF ⊔ A.M)) (hz : z ∈ Gal (D.kF ⊔ A.M)) :
    A.ψ (y * z) = A.ψ y * A.ψ z := A.rep.1 y hy z hz

theorem psi_one : A.ψ 1 = 1 := by
  have h := psi_mul A (one_mem _) (one_mem _)
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem axisCharacterValue_mul {y z : AbsGaloisRat} (hy : y ∈ Gal (D.kF ⊔ A.M)) (hz : z ∈ Gal (D.kF ⊔ A.M)) :
    axisCharacterValue A (y * z) = axisCharacterValue A y * axisCharacterValue A z := by
  simp [axisCharacterValue, psi_mul A hy hz, Units.val_mul, Matrix.mul_apply]

theorem axisCharacterValue_one : axisCharacterValue A 1 = 1 := by simp [axisCharacterValue, psi_one]

variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c)
include hk hv

theorem axisCharacterValue_mem {y : AbsGaloisRat} (hy : y ∈ Gal (D.kF ⊔ A.M)) : axisCharacterValue A y ∈ k.O := by
  rw [hk]; exact hv y hy

def axisCharacterUnit (y : AbsGaloisRat) (hy : y ∈ Gal (D.kF ⊔ A.M)) : k.Oˣ where
  val := ⟨axisCharacterValue A y, axisCharacterValue_mem A k hk hv hy⟩
  inv := ⟨axisCharacterValue A y⁻¹, axisCharacterValue_mem A k hk hv (inv_mem hy)⟩
  val_inv := Subtype.ext (by simp [← axisCharacterValue_mul A hy (inv_mem hy), axisCharacterValue_one])
  inv_val := Subtype.ext (by simp [← axisCharacterValue_mul A (inv_mem hy) hy, axisCharacterValue_one])

theorem coe_axisCharacterUnit (y : AbsGaloisRat) (hy : y ∈ Gal (D.kF ⊔ A.M)) : ((axisCharacterUnit A k hk hv y hy : k.O) : DworkFamily.St.Ql B.p) = axisCharacterValue A y := rfl

theorem axisCharacterUnit_mul {y z : AbsGaloisRat} (hy : y ∈ Gal (D.kF ⊔ A.M)) (hz : z ∈ Gal (D.kF ⊔ A.M)) :
    axisCharacterUnit A k hk hv (y * z) (mul_mem hy hz) = axisCharacterUnit A k hk hv y hy * axisCharacterUnit A k hk hv z hz :=
  Units.ext (Subtype.ext (by simp [coe_axisCharacterUnit, axisCharacterValue_mul A hy hz]))

theorem axisCharacterUnit_one : axisCharacterUnit A k hk hv 1 (one_mem _) = 1 :=
  Units.ext (Subtype.ext (by simp [coe_axisCharacterUnit, axisCharacterValue_one]))

def monomialCocycle₂ (b : ZMod B.p) (g : 𝔾 B.p) : k.Oˣ :=
  if h : toAbsoluteGalois B.p g ∈ Gal D.K then axisCharacterUnit A k hk hv (kq A (toAbsoluteGalois B.p g) b) (kq_mem_gal_sup A h b) else 1

theorem monomialCocycle_of_mem {g : 𝔾 B.p} (h : toAbsoluteGalois B.p g ∈ Gal D.K) (b : ZMod B.p) :
    monomialCocycle₂ A k hk hv b g = axisCharacterUnit A k hk hv (kq A (toAbsoluteGalois B.p g) b) (kq_mem_gal_sup A h b) := dif_pos h

theorem monomialCocycle_mul {g h : 𝔾 B.p} (hg : toAbsoluteGalois B.p g ∈ Gal D.K) (hh : toAbsoluteGalois B.p h ∈ Gal D.K) (b : ZMod B.p) :
    monomialCocycle₂ A k hk hv b (g * h) = monomialCocycle₂ A k hk hv (affineIndexAction A (toAbsoluteGalois B.p h) b) g * monomialCocycle₂ A k hk hv b h := by
  have hgh : toAbsoluteGalois B.p (g * h) ∈ Gal D.K := by rw [map_mul]; exact mul_mem hg hh
  rw [monomialCocycle_of_mem A k hk hv hgh, monomialCocycle_of_mem A k hk hv hg, monomialCocycle_of_mem A k hk hv hh, ← axisCharacterUnit_mul]
  congr 1
  rw [map_mul]; exact kq_mul_cocycle A (gal_K_le_gal_F₃ hg) (gal_K_le_gal_F₃ hh) b

theorem monomialCocycle_one (b : ZMod B.p) : monomialCocycle₂ A k hk hv b 1 = 1 := by
  have h1 : toAbsoluteGalois B.p (1 : 𝔾 B.p) ∈ Gal D.K := by rw [map_one]; exact one_mem _
  rw [monomialCocycle_of_mem A k hk hv h1]
  have : kq A (toAbsoluteGalois B.p 1) b = 1 := by rw [map_one]; exact cosetCocycle_one₃ A b
  rw [← axisCharacterUnit_one A k hk hv]
  congr 1

end ArtinGaloisProofs.rk_ax
