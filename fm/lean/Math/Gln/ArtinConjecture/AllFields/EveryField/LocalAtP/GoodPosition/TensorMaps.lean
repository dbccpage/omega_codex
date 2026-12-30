import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Devissage
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace Cramer
open LinearDevissage Matrix
variable (D : Def K C S ν) (b : Module.Basis ι C S) (μ : S →ₐ[C] Matrix n n C)

variable (ν) in
def tensorRightMap₂ : (n → C) →ₗ[C] Matrix (ν × n) (ν × ι) C where
  toFun m := prj ν (.of fun i l => (μ (b l) *ᵥ m) i)
  map_add' _ _ := by ext i j; by_cases h : i.1 = j.1 <;> simp [prj, mulVec_add, h]
  map_smul' _ _ := by ext; simp [prj, mulVec_smul]

theorem sum_mul (f : S →ₗ[C] C) (s l) : ∑ j, f (b j) * Algebra.leftMulMatrix b s j l = f (s * b l) := by
  rw [← b.sum_repr (s * b l), map_sum]; simp [Algebra.leftMulMatrix_eq_repr_mul, mul_comm]

theorem devHom_ten_leftMulMatrix (m) : LinearDevissage.Hom (tensorRightMap₂ ν b μ m) (D.on (Algebra.leftMulMatrix b)) (D.on μ) := hom_prj D fun s => Matrix.ext fun i l =>
  (sum_mul b ⟨⟨fun s => (μ s *ᵥ m) i, by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩ s l).trans
    (show (μ (s * b l) *ᵥ m) i = (μ s *ᵥ μ (b l) *ᵥ m) i by simp)

theorem hom_red (a : C) : LinearDevissage.Hom (a • D.red b) (D.on (Algebra.leftMulMatrix b)) D.res := fun w => by
  rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1; ext i j
  simpa [Def.red, Matrix.mul_apply, Fintype.sum_prod_type, on_apply, res_apply] using sum_mul b D.r.toLinearMap (D.U (weilToGalois w) i j.1) j.2

variable {D μ} {μ' : S →ₐ[C] Matrix n' n' C} {x : n → C} {y : Matrix n' n C} (s : Small D.r μ μ' x y)

theorem prj_mul (z : Matrix n ι C) : prj ν y * prj ν z = prj ν (y * z) :=
  ext_iff_mulVec.2 fun v => funext fun i => by simp only [← mulVec_mulVec, prj_mulVec]

include s
theorem prj_mul_ten (m) : prj ν y * tensorRightMap₂ ν b μ m = tensorRightMap₂ ν b μ' (y *ᵥ m) :=
  (prj_mul _).trans (congrArg (prj ν) (Matrix.ext fun i l => show (y *ᵥ μ (b l) *ᵥ m) i = (μ' (b l) *ᵥ y *ᵥ m) i by simp [s.right]))

theorem tensorRightMap_smul (a : C) : tensorRightMap₂ ν b μ (a • x) = inc ν x * (a • D.red b) := by
  rw [_root_.map_smul, Matrix.mul_smul]; congr 1; ext i j
  by_cases h : i.1 = j.1 <;> simp [tensorRightMap₂, prj, inc, Def.red, Matrix.mul_apply, s.left, mul_comm, h]

end Cramer
end ArtinAllFields.EF.LocalAtP
