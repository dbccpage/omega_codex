import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open scoped Matrix
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (s : Fin n → R) (x y : Mat n R) (d : Fin (n + 1) → Rˣ)

def symmetrizingWeight (i k : Fin (n + 1)) : R := ∏ j with (i.1 ≤ j.1 ↔ j.1 < k.1), s j
def symLinearMap₃ : Mat n R →ₗ[R] Mat n R := ⟨⟨fun y => sym s ⟨y, 0⟩, fun _ _ => Matrix.ext fun _ _ => mul_add ..⟩, fun _ _ => Matrix.ext fun _ _ => mul_left_comm ..⟩
theorem sym_eq (a : El n R) : sym s a = symLinearMap₃ s a.y := rfl
theorem symLinearMap_apply (i k) : symLinearMap₃ s y i k = symmetrizingWeight s i k * y i k := rfl
@[simp] theorem symLinearMap_diag (i) : symLinearMap₃ s y i i = y i i := by rw [symLinearMap_apply, symmetrizingWeight, Finset.prod_filter, Finset.prod_eq_one fun _ _ => if_neg (by omega), one_mul]
@[simp] theorem symLinearMap_one : symLinearMap₃ s 1 = 1 := by ext i k; rcases eq_or_ne i k with rfl | h; exacts [symLinearMap_diag .., by simp [symLinearMap_apply, h]]
@[simp] theorem symLinearMap_mul : symLinearMap₃ s (triangularAlgebraMul (s ^ 2) x y) = symLinearMap₃ s x * symLinearMap₃ s y := by
  ext i k
  simp only [symLinearMap_apply, orderMul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  suffices symmetrizingWeight s i k * cst (s ^ 2) i m k = symmetrizingWeight s i m * symmetrizingWeight s m k by linear_combination x i m * y m k * this
  simp only [cst, symmetrizingWeight, Finset.prod_filter, ← Finset.prod_mul_distrib, Pi.pow_apply]
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> first | ring1 | omega
@[simp] theorem symLinearMap_iterate (k) : symLinearMap₃ s ((triangularAlgebraMul (s ^ 2) y)^[k] 1) = symLinearMap₃ s y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', symLinearMap_mul, ih, ← pow_succ']
theorem symLinearMap_transpose : (symLinearMap₃ s y)ᵀ = symLinearMap₃ s yᵀ := Matrix.ext fun i k => congrArg (Finset.prod · s * y k i) (Finset.filter_congr fun _ _ => by omega)
theorem symLinearMap_map (f : R →+* R') : (symLinearMap₃ s y).map f = symLinearMap₃ (f ∘ s) (y.map f) := by ext; simp [symLinearMap_apply, symmetrizingWeight]

def diagU : (Mat n R)ˣ := ⟨.diagonal fun i => d i, .diagonal fun i => ↑(d i)⁻¹, by simp, by simp⟩
def cj : Mat n R →ₐ[R] Mat n R := .ofLinearMap (.mulLeftRight R (↑(diagU d), ↑(diagU d)⁻¹)) (by simp [-Matrix.coe_units_inv]) (by simp [mul_assoc, -Matrix.coe_units_inv])
theorem diagonalConj_apply₂ (i k) : cj d y i k = d i * y i k * ↑(d k)⁻¹ := by simp [cj, diagU]
theorem diagonalConj_diagonalConj_inv : cj d (cj d⁻¹ y) = y := by ext; simp [diagonalConj_apply₂, mul_assoc]
theorem transpose_diagonal_conj : (cj d y)ᵀ = cj d⁻¹ yᵀ := by ext; simp [diagonalConj_apply₂]; ring
theorem det_diagonalConj₂ : (cj d y).det = y.det := Matrix.det_units_conj (diagU d) y
theorem charpoly_diagonal_conj : (cj d y).charpoly = y.charpoly := by simpa [cj] using Matrix.charpoly_units_conj (diagU d) y
theorem diagonalConj_map (f : R →+* R') : (cj d y).map f = cj (fun i => (d i).map f) (y.map f) := by ext; simp [diagonalConj_apply₂]

variable {s} (u : ∀ j, IsUnit (s j))
include u
theorem isUnit_sw (i k) : IsUnit (symmetrizingWeight s i k) := IsUnit.prod_iff.2 fun j _ => u j
theorem symLinearMap_bijective : Bijective (symLinearMap₃ s) := ⟨fun _ _ e => Matrix.ext fun i k => (isUnit_sw u i k).mul_left_cancel (congrFun₂ e i k),
  fun y => ⟨.of fun i k => Ring.inverse (symmetrizingWeight s i k) * y i k, Matrix.ext fun i k => Ring.mul_inverse_cancel_left _ _ (isUnit_sw u i k)⟩⟩
theorem exists_diag : ∃ d, ∀ y, toMat (s ^ 2) y = cj d (symLinearMap₃ s y) := by
  refine ⟨fun i => (isUnit_sw u 0 i).unit, fun y => Matrix.ext fun i k => ?_⟩
  rw [diagonalConj_apply₂, Units.eq_mul_inv_iff_mul_eq, toMat_apply, symLinearMap_apply, IsUnit.unit_spec, IsUnit.unit_spec]
  suffices wt (s ^ 2) i k * symmetrizingWeight s 0 k = symmetrizingWeight s 0 i * symmetrizingWeight s i k by linear_combination y i k * this
  simp only [wt, symmetrizingWeight, Finset.prod_filter, ← Finset.prod_mul_distrib, Pi.pow_apply]
  have := Fin.val_zero (n + 1)
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> first | ring1 | omega

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
