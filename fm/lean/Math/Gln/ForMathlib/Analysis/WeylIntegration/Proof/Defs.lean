import Gln.ForMathlib.Analysis.WeylIntegration.Defs
import Gln.ForMathlib.LinearAlgebra.CayleyTransform.Defs

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate
open Science.CliqueDecomposition (LabelPair)

noncomputable section

namespace Science.WeylIntegration

abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

abbrev Coords (n : ℕ) : Type := (Fin n → ℝ) × (LabelPair n → ℂ)

variable {n : ℕ}

theorem hermOfCoords_apply (x : Coords n) (i j : Fin n) :
    (hermOfCoords x : Mat n) i j = if h : i < j then x.2 ⟨(i, j), h⟩
      else if h' : j < i then conj (x.2 ⟨(j, i), h'⟩) else (x.1 i : ℂ) := rfl

theorem hermOfCoords_apply_self (x : Coords n) (i : Fin n) :
    (hermOfCoords x : Mat n) i i = (x.1 i : ℂ) := by
  simp [hermOfCoords_apply]

theorem hermOfCoords_apply_upper (x : Coords n) (p : LabelPair n) :
    (hermOfCoords x : Mat n) p.1.1 p.1.2 = x.2 p := by
  simp [hermOfCoords_apply, p.2]

theorem hermOfCoords_apply_lower (x : Coords n) (p : LabelPair n) :
    (hermOfCoords x : Mat n) p.1.2 p.1.1 = conj (x.2 p) := by
  simp [hermOfCoords_apply, p.2, p.2.not_gt]

def toMat : Coords n →L[ℝ] Mat n where
  toFun x := (hermOfCoords x : Mat n)
  map_add' := by
    intro x y
    ext i j
    simp only [Matrix.add_apply, hermOfCoords_apply]
    split_ifs <;> simp
  map_smul' := by
    intro c x
    ext i j
    simp only [Matrix.smul_apply, hermOfCoords_apply]
    split_ifs <;> simp
  cont := by
    refine continuous_matrix fun i j => ?_
    simp only [hermOfCoords_apply]
    split_ifs <;> fun_prop

@[simp] theorem toMat_apply (x : Coords n) : toMat x = (hermOfCoords x : Mat n) := rfl

def ofMat : Mat n →L[ℝ] Coords n where
  toFun A := (fun i => (A i i).re, fun p => A p.1.1 p.1.2)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro c x; ext <;> simp
  cont := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun p => ?_)
    · exact Complex.continuous_re.comp (continuous_id.matrix_elem i i)
    · exact continuous_id.matrix_elem _ _

theorem ofMat_apply (A : Mat n) : ofMat A = (fun i => (A i i).re, fun p => A p.1.1 p.1.2) := rfl

theorem ofMat_toMat (x : Coords n) : ofMat (toMat x) = x := by
  rw [ofMat_apply]
  ext
  · simp [hermOfCoords_apply_self]
  · simp [hermOfCoords_apply_upper]

theorem toMat_ofMat {A : Mat n} (hA : A.IsHermitian) : toMat (ofMat A) = A := by
  ext i j
  rw [toMat_apply, hermOfCoords_apply, ofMat_apply]
  split_ifs with h h'
  · rfl
  · exact hA.apply i j
  · obtain rfl : i = j := le_antisymm (not_lt.1 h') (not_lt.1 h)
    exact hA.coe_re_apply_self i

def hermHomeo : Coords n ≃ₜ Herm n where
  toFun := hermOfCoords
  invFun H := ofMat (H : Mat n)
  left_inv := fun x => ofMat_toMat x
  right_inv := fun H => Subtype.ext (toMat_ofMat (Herm.isHermitian H))
  continuous_toFun := Continuous.subtype_mk toMat.continuous _
  continuous_invFun := ofMat.continuous.comp continuous_subtype_val

def adCoords (A : Mat n) : Coords n →L[ℝ] Coords n where
  toFun x := ofMat (A * toMat x * star A)
  map_add' := by intro x y; rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' := by
    intro c x
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]
  cont := ofMat.continuous.comp ((continuous_const.mul toMat.continuous).mul continuous_const)

def cayleyMat (H : Mat n) : Mat n := SymmetricSpaces.cayley (Complex.I • H)

def cayleyInvMat (U : Mat n) : Mat n := Complex.I • ((1 - U) * (1 + U)⁻¹)

private theorem star_one_sub (H : Herm n) :
    star (1 - Complex.I • (H : Mat n)) = 1 + Complex.I • (H : Mat n) := by
  have h : star (H : Mat n) = H := H.2
  simp [star_smul, h]

private theorem star_one_add (H : Herm n) :
    star (1 + Complex.I • (H : Mat n)) = 1 - Complex.I • (H : Mat n) := by
  rw [← star_one_sub, star_star]

private theorem one_add_mul_one_sub (H : Mat n) :
    (1 + Complex.I • H) * (1 - Complex.I • H) = 1 + H * H := by
  simp [add_mul, mul_sub, smul_smul]
  abel

private theorem one_sub_mul_one_add (H : Mat n) :
    (1 - Complex.I • H) * (1 + Complex.I • H) = 1 + H * H := by
  simp [sub_mul, mul_add, smul_smul, smul_sub]
  abel

open scoped ComplexOrder in
private theorem det_one_add_sq_ne_zero (H : Herm n) : (1 + (H : Mat n) * H).det ≠ 0 := by
  have h : (H : Mat n)ᴴ = H := H.2
  have h1 : ((H : Mat n) * H).PosSemidef := by
    simpa [h] using posSemidef_conjTranspose_mul_self (H : Mat n)
  have h2 := (PosDef.one.add_posSemidef h1).isUnit
  exact ((isUnit_iff_isUnit_det _).1 h2).ne_zero

theorem det_one_sub_ne_zero (H : Herm n) : (1 - Complex.I • (H : Mat n)).det ≠ 0 := by
  have h := det_one_add_sq_ne_zero H
  rw [← one_add_mul_one_sub, det_mul] at h
  exact right_ne_zero_of_mul h

theorem det_one_add_ne_zero (H : Herm n) : (1 + Complex.I • (H : Mat n)).det ≠ 0 := by
  have h := det_one_add_sq_ne_zero H
  rw [← one_add_mul_one_sub, det_mul] at h
  exact left_ne_zero_of_mul h

theorem norm_det_one_add (H : Herm n) :
    ‖(1 + Complex.I • (H : Mat n)).det‖ = ‖(1 - Complex.I • (H : Mat n)).det‖ := by
  rw [← star_one_sub, star_eq_conjTranspose, det_conjTranspose, norm_star]

private theorem cayleyMat_mem (H : Herm n) : cayleyMat (H : Mat n) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff']
  have hB := (det_one_sub_ne_zero H).isUnit
  have hA := (det_one_add_ne_zero H).isUnit
  have hs : star (1 - Complex.I • (H : Mat n))⁻¹ = (1 + Complex.I • (H : Mat n))⁻¹ := by
    rw [star_eq_conjTranspose, conjTranspose_nonsing_inv, ← star_eq_conjTranspose, star_one_sub]
  unfold cayleyMat SymmetricSpaces.cayley
  rw [star_mul, hs, star_one_add, mul_assoc, ← mul_assoc (1 - _), one_sub_mul_one_add,
    ← one_add_mul_one_sub, mul_assoc, mul_nonsing_inv _ hB, mul_one, nonsing_inv_mul _ hA]

def cayley (H : Herm n) : unitaryGroup (Fin n) ℂ := ⟨cayleyMat (H : Mat n), cayleyMat_mem H⟩

def offDiagUnitary (z : LabelPair n → ℂ) : unitaryGroup (Fin n) ℂ := cayley (hermOfCoords (0, z))

def conjChart (x : Coords n) : Coords n :=
  ofMat (cayleyMat (toMat (0, x.2)) * toMat (x.1, 0) * star (cayleyMat (toMat (0, x.2))))

def offDiagDeriv (z : LabelPair n → ℂ) : (LabelPair n → ℂ) →L[ℝ] (LabelPair n → ℂ) :=
  (2 : ℝ) • ((ContinuousLinearMap.snd ℝ _ _).comp
    ((adCoords (1 + Complex.I • toMat ((0 : Fin n → ℝ), z))⁻¹).comp (ContinuousLinearMap.inr ℝ _ _)))

def orbitalIntegral (μ : Measure (unitaryGroup (Fin n) ℂ)) (B : Herm n) (h : Fin n → ℝ) : ℝ :=
  ∫ U, Real.exp (∑ i, h i * ((hermConj U B : Mat n) i i).re) ∂μ

end Science.WeylIntegration
