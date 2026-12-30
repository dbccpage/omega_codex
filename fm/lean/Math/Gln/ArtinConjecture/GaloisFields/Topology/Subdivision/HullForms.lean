import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.HermitianForms.VariationalInequality
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.Z Matrix
open scoped Classical ComplexOrder

def SmallForm : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (x x' : X.H) (α β : ℝ),
  x ∈ X.cone → x' ∈ X.cone → (∀ v : Fin N → K, α * X.columnLength x v ≤ β * X.columnLength x' v) →
  ∀ (σ : X.Φ) (w : Fin N → ℂ), α * (star w ⬝ᵥ (hm (x σ))⁻¹ *ᵥ w).re ≤ β * (star w ⬝ᵥ (hm (x' σ))⁻¹ *ᵥ w).re

theorem qsmul {n : ℕ} (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (star x ⬝ᵥ ((r : ℂ) • M) *ᵥ x).re = r * (star x ⬝ᵥ M *ᵥ x).re := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem inv_fwd {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (h : ∀ w, a * (star w ⬝ᵥ A⁻¹ *ᵥ w).re ≤ b * (star w ⬝ᵥ B⁻¹ *ᵥ w).re) (x : Fin n → ℂ) :
    a * (star x ⬝ᵥ B *ᵥ x).re ≤ b * (star x ⬝ᵥ A *ᵥ x).re := by
  have hA' : ((a : ℂ) • A⁻¹).PosDef := hA.inv.smul (by exact_mod_cast ha)
  have hB' : ((b : ℂ) • B⁻¹).PosDef := hB.inv.smul (by exact_mod_cast hb)
  have key := inv_anti _ _ hA' hB' 1 one_pos (fun w => by rw [qsmul, qsmul, one_mul]; exact h w) x
  have iA : ((a : ℂ) • A⁻¹)⁻¹ = ((a⁻¹ : ℝ) : ℂ) • A := by
    have := Matrix.inv_smul' A⁻¹ (Units.mk0 (a : ℂ) (by exact_mod_cast ha.ne'))
      (isUnit_iff_ne_zero.2 hA.inv.det_pos.ne')
    rw [Units.smul_def, Units.val_mk0] at this
    rw [this, Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne'), Units.smul_def]
    simp
  have iB : ((b : ℂ) • B⁻¹)⁻¹ = ((b⁻¹ : ℝ) : ℂ) • B := by
    have := Matrix.inv_smul' B⁻¹ (Units.mk0 (b : ℂ) (by exact_mod_cast hb.ne'))
      (isUnit_iff_ne_zero.2 hB.inv.det_pos.ne')
    rw [Units.smul_def, Units.val_mk0] at this
    rw [this, Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.2 hB.det_pos.ne'), Units.smul_def]
    simp
  rw [iA, iB, qsmul, qsmul, one_mul] at key
  have h1 : a * (b * (b⁻¹ * (star x ⬝ᵥ B *ᵥ x).re)) ≤ a * (b * (a⁻¹ * (star x ⬝ᵥ A *ᵥ x).re)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hb.le) ha.le
  have e1 : a * (b * (b⁻¹ * (star x ⬝ᵥ B *ᵥ x).re)) = a * (star x ⬝ᵥ B *ᵥ x).re := by field_simp
  have e2 : a * (b * (a⁻¹ * (star x ⬝ᵥ A *ᵥ x).re)) = b * (star x ⬝ᵥ A *ᵥ x).re := by field_simp
  linarith

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def PointHermitianValue (X : Setup K N) (σ : X.Φ) (x : Fin N → ℂ) (z : X.H) : ℝ := (star x ⬝ᵥ hm (z σ) *ᵥ x).re

theorem isLinearMap_Fq (X : Setup K N) (σ : X.Φ) (x : Fin N → ℂ) : IsLinearMap ℝ (PointHermitianValue X σ x) where
  map_add z z' := by
    simp only [PointHermitianValue, Pi.add_apply, ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_add, add_mulVec, dotProduct_add, Complex.add_re]
  map_smul r z := by
    simp only [PointHermitianValue, Pi.smul_apply, ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_smul, smul_eq_mul]
    rw [qsmul]

theorem smul_cone (X : Setup K N) {z : X.H} (hz : z ∈ X.cone) {r : ℝ} (hr : 0 < r) : r • z ∈ X.cone := fun σ => by
  rw [Pi.smul_apply, ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_smul]
  exact (hz σ).smul (by exact_mod_cast hr)

end ArtinGaloisProofs.SubdivisionArgument
