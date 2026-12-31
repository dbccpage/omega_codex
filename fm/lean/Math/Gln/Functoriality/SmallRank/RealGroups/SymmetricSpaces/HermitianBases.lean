import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n × Fin 2)
def ip (X Y : M n) : ℝ := (Xᴴ * Y).trace.re
def toM : E n ≃ₗ[ℝ] M n where
  toFun x := of fun a b => ⟨x (a, b, 0), x (a, b, 1)⟩
  invFun X := WithLp.toLp 2 fun p => if p.2.2 = 0 then (X p.1 p.2.1).re else (X p.1 p.2.1).im
  map_add' x y := by ext a b; apply Complex.ext <;> simp
  map_smul' c x := by ext a b; apply Complex.ext <;> simp
  left_inv x := by
    ext ⟨a, b, c⟩; fin_cases c <;> simp
  right_inv X := by ext a b <;> simp

theorem inner_eq (x y : E n) : inner ℝ x y = ip (toM x) (toM y) := by
  simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Complex.re_sum]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [toM, Fin.sum_univ_two, Complex.mul_re]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem realTraceInner_add_left (X X' Y : M n) : ip (X + X') Y = ip X Y + ip X' Y := by
  simp [ip, conjTranspose_add, Matrix.add_mul, trace_add]
theorem realTraceInner_smul_left (c : ℝ) (X Y : M n) : ip (c • X) Y = c * ip X Y := by
  simp [ip, conjTranspose_smul, trace_smul]
theorem realTraceInner_add_right (X Y Y' : M n) : ip X (Y + Y') = ip X Y + ip X Y' := by
  simp [ip, Matrix.mul_add, trace_add]
theorem realTraceInner_smul_right (c : ℝ) (X Y : M n) : ip X (c • Y) = c * ip X Y := by
  simp [ip, trace_smul]
theorem realTraceInner_sum_right {α : Type} (s : Finset α) (X : M n) (f : α → M n) : ip X (∑ a ∈ s, f a) = ∑ a ∈ s, ip X (f a) := by
  simp [ip, Matrix.mul_sum, trace_sum]
theorem realTraceInner_comm (X Y : M n) : ip X Y = ip Y X := by
  rw [ip, ip, show Yᴴ * X = (Xᴴ * Y)ᴴ by simp, trace_conjTranspose]; simp

def hP (n : ℕ) : Submodule ℝ (E n) where
  carrier := {x | (toM x)ᴴ = toM x}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_add, conjTranspose_add] at *; rw [hx, hy]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at *
    rw [conjTranspose_smul, hx]; simp
def hK (n : ℕ) : Submodule ℝ (E n) where
  carrier := {x | (toM x)ᴴ = -toM x}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_add, conjTranspose_add] at *; rw [hx, hy, neg_add]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at *
    rw [conjTranspose_smul, hx]; simp

abbrev ιP (n : ℕ) := Fin (Module.finrank ℝ (hP n))
abbrev ιK (n : ℕ) := Fin (Module.finrank ℝ (hK n))
def bP (n : ℕ) : OrthonormalBasis (ιP n) ℝ (hP n) := stdOrthonormalBasis ℝ (hP n)
def bK (n : ℕ) : OrthonormalBasis (ιK n) ℝ (hK n) := stdOrthonormalBasis ℝ (hK n)
def HermitianBasisMatrix₂ (i : ιP n) : M n := toM (bP n i).1
def SkewHermitianBasisMatrix (a : ιK n) : M n := toM (bK n a).1

theorem hermitian_conjTranspose_Yv (i : ιP n) : (HermitianBasisMatrix₂ i)ᴴ = HermitianBasisMatrix₂ i := (bP n i).2
theorem conjTranspose_Xv_eq_neg (a : ιK n) : (SkewHermitianBasisMatrix a)ᴴ = -SkewHermitianBasisMatrix a := (bK n a).2

theorem ip_Yv_Yv_orthonormal (i j : ιP n) : ip (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ j) = if i = j then 1 else 0 := by
  rw [HermitianBasisMatrix₂, HermitianBasisMatrix₂, ← inner_eq, ← Submodule.coe_inner, orthonormal_iff_ite.1 (bP n).orthonormal]
theorem ip_Xv_Xv_orthonormal (a b : ιK n) : ip (SkewHermitianBasisMatrix a) (SkewHermitianBasisMatrix b) = if a = b then 1 else 0 := by
  rw [SkewHermitianBasisMatrix, SkewHermitianBasisMatrix, ← inner_eq, ← Submodule.coe_inner, orthonormal_iff_ite.1 (bK n).orthonormal]

theorem sum_ip_smul_Yv_of_hermitian {Z : M n} (hZ : Zᴴ = Z) : ∑ i, ip (HermitianBasisMatrix₂ i) Z • HermitianBasisMatrix₂ i = Z := by
  have hz : toM.symm Z ∈ hP n := by show (toM (toM.symm Z))ᴴ = _; rw [LinearEquiv.apply_symm_apply, hZ]
  have := congrArg (fun v : hP n => toM (v : E n)) ((bP n).sum_repr' ⟨_, hz⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearEquiv.apply_symm_apply] at this
  conv_rhs => rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_inner, inner_eq, LinearEquiv.apply_symm_apply]; rfl
theorem sum_ip_smul_Xv_of_skewHermitian {Z : M n} (hZ : Zᴴ = -Z) : ∑ a, ip (SkewHermitianBasisMatrix a) Z • SkewHermitianBasisMatrix a = Z := by
  have hz : toM.symm Z ∈ hK n := by show (toM (toM.symm Z))ᴴ = _; rw [LinearEquiv.apply_symm_apply, hZ]
  have := congrArg (fun v : hK n => toM (v : E n)) ((bK n).sum_repr' ⟨_, hz⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearEquiv.apply_symm_apply] at this
  conv_rhs => rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_inner, inner_eq, LinearEquiv.apply_symm_apply]; rfl

end UnitaryBaseChange.Sy
