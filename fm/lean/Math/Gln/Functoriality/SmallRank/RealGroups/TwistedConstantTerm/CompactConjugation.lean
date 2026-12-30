import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.ExteriorCommutator
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.VectorField
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def GroupConjMatrix (g : GC N) (V : Mx N) : Mx N := g.val * V * (g⁻¹ : GC N).val
def CgL (g : GC N) : Mx N →ₗ[ℝ] Mx N where
  toFun := GroupConjMatrix g
  map_add' A B := by simp only [GroupConjMatrix, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [GroupConjMatrix, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem Cg_Y {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : ιP N) : GroupConjMatrix g (HermitianBasisMatrix₂ j) = ∑ i, (SymmetricComplexGL N).adp g i j • HermitianBasisMatrix₂ i := by
  have h := (SymmetricComplexGL N).adjointNoncompactEq g hg j
  have e : g.val * HermitianBasisMatrix₂ j = (∑ i, (SymmetricComplexGL N).adp g i j • HermitianBasisMatrix₂ i) * g.val := h
  rw [GroupConjMatrix, e, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
theorem casimir_sum_groupConjMatrix_invariant {E : Type} [AddCommGroup E] [Module ℝ E] (f : Mx N →ₗ[ℝ] Mx N →ₗ[ℝ] E) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) :
    ∑ i, f (GroupConjMatrix g (HermitianBasisMatrix₂ i)) (GroupConjMatrix g (HermitianBasisMatrix₂ i)) = ∑ i, f (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ i) := by
  have o : (SymmetricComplexGL N).adp g * ((SymmetricComplexGL N).adp g)ᵀ = 1 := mul_eq_one_comm.1 ((SymmetricComplexGL N).adjointP_orthogonal g hg)
  have t : ∀ i, f (GroupConjMatrix g (HermitianBasisMatrix₂ i)) (GroupConjMatrix g (HermitianBasisMatrix₂ i)) = ∑ x, ∑ y, ((SymmetricComplexGL N).adp g x i * (SymmetricComplexGL N).adp g y i) • f (HermitianBasisMatrix₂ x) (HermitianBasisMatrix₂ y) := fun i => by
    rw [Cg_Y hg, map_sum f, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul f, LinearMap.smul_apply, map_sum (f (HermitianBasisMatrix₂ x)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, smul_smul]
  simp only [t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ y, ∑ i, (SymmetricComplexGL N).adp g x i * (SymmetricComplexGL N).adp g y i = if x = y then 1 else 0 := fun y => by
    have := congrFun (congrFun o x) y
    simpa [mul_apply, Matrix.one_apply] using this
  simp [e]
theorem K_ex {X : Mx N} (hX' : Xᴴ = -X) (t : ℝ) : (SymmetricComplexGL N).ex (gZ X) t ∈ (SymmetricComplexGL N).K :=
  hX (y := fun a => ip (SkewHermitianBasisMatrix a) X) (sum_ip_smul_Xv_of_skewHermitian hX').symm t
theorem ex_conj (g : GC N) (X : Mx N) (t : ℝ) : g * (SymmetricComplexGL N).ex (gZ X) t * g⁻¹ = (SymmetricComplexGL N).ex (gZ (GroupConjMatrix g X)) t := by
  refine Units.ext ?_
  have a : ∀ Z : (SymmetricComplexGL N).g, ((SymmetricComplexGL N).ex Z t).val = NormedSpace.exp (t • Z.1) := fun Z => by
    have := (SymmetricComplexGL N).r_ex Z t; exact this
  rw [Units.val_mul, Units.val_mul, a, a]
  have := Matrix.exp_units_conj g (t • X)
  have e2 : g.val * (t • X) * (g⁻¹ : GC N).val = t • (g.val * X * (g⁻¹ : GC N).val) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  show _ = NormedSpace.exp (t • (g.val * X * (g⁻¹ : GC N).val))
  rw [← e2]
  exact this.symm
def CompactActionDerivExtended (X : Mx N) : CochainMatrix N δ := dLam ((bX X).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) + oK (w.dW (gZ X))
theorem Dk_eq_Dq_of_skewHermitian {X : Mx N} (h : Xᴴ = -X) : CompactActionDeriv w (gZ X) (fun a => ip (SkewHermitianBasisMatrix a) X) = CompactActionDerivExtended w X := by
  rw [CompactActionDeriv, CompactActionDerivExtended, show (∑ a, ip (SkewHermitianBasisMatrix a) X • (SymmetricComplexGL N).c a) = bX X from sum_ip_smul_eq_bX h]
theorem Dx_eq_Dq_Xo (i : ιP N) (I : Finset ℕ) : CompactDerivAlongBasis I w i = CompactActionDerivExtended w (CompactPart I (HermitianBasisMatrix₂ i)) := (Dk_eq_Dq_of_skewHermitian w (Xo_skewHermitian I (hermitian_conjTranspose_Yv i)))
theorem hkq {X : Mx N} (h : Xᴴ = -X) : HasEntrywiseDerivAlong (fun t => (SymmetricComplexGL N).ex (gZ X) t) (kA w) (CompactActionDerivExtended w X) := by
  rw [← Dk_eq_Dq_of_skewHermitian w h]; exact hkA w (y := fun a => ip (SkewHermitianBasisMatrix a) X) (sum_ip_smul_Xv_of_skewHermitian h).symm
theorem Mf_unique {X Y : Type} {f : ℝ → Matrix X Y ℂ} {D D' : Matrix X Y ℂ} (h : HasEntrywiseDerivAt f D 0) (h' : HasEntrywiseDerivAt f D' 0) : D = D' :=
  Matrix.ext fun P Q => (h P Q).unique (h' P Q)
theorem Mf_const_mul {X Y T : Type} [Fintype X] {f : ℝ → Matrix X Y ℂ} {D} (M : Matrix T X ℂ) (h : HasEntrywiseDerivAt f D 0) : HasEntrywiseDerivAt (fun t => M * f t) (M * D) 0 := fun P Q => by
  simp only [mul_apply]; exact HasDerivAt.fun_sum fun j _ => (h j Q).const_mul _
theorem Mf_mul_const {X Y T : Type} [Fintype Y] {f : ℝ → Matrix X Y ℂ} {D} (M : Matrix Y T ℂ) (h : HasEntrywiseDerivAt f D 0) : HasEntrywiseDerivAt (fun t => f t * M) (D * M) 0 := fun P Q => by
  simp only [mul_apply]; exact HasDerivAt.fun_sum fun j _ => (h P j).mul_const _
theorem Cg_skew {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) {X : Mx N} (h : Xᴴ = -X) : (GroupConjMatrix g X)ᴴ = -GroupConjMatrix g X := by
  simp only [GroupConjMatrix, conjTranspose_mul, h, inv_val_eq_conjTranspose_of_unitary hg, conjTranspose_conjTranspose]
  simp [Matrix.mul_assoc]
theorem Cg_herm {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) {X : Mx N} (h : Xᴴ = X) : (GroupConjMatrix g X)ᴴ = GroupConjMatrix g X := by
  simp only [GroupConjMatrix, conjTranspose_mul, h, inv_val_eq_conjTranspose_of_unitary hg, conjTranspose_conjTranspose, Matrix.mul_assoc]
theorem kA_mul_Dq {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) {X : Mx N} (h : Xᴴ = -X) : kA w g * CompactActionDerivExtended w X = CompactActionDerivExtended w (GroupConjMatrix g X) * kA w g := by
  have a : HasEntrywiseDerivAt (fun t => kA w g * kA w ((SymmetricComplexGL N).ex (gZ X) t)) (kA w g * CompactActionDerivExtended w X) 0 := (hkq w h).mulL _
  have b : HasEntrywiseDerivAt (fun t => kA w ((SymmetricComplexGL N).ex (gZ (GroupConjMatrix g X)) t) * kA w g) (CompactActionDerivExtended w (GroupConjMatrix g X) * kA w g) 0 := (hkq w (Cg_skew hg h)).mulR _
  have e : (fun t => kA w g * kA w ((SymmetricComplexGL N).ex (gZ X) t)) = fun t => kA w ((SymmetricComplexGL N).ex (gZ (GroupConjMatrix g X)) t) * kA w g := funext fun t => by
    rw [← kA_mul_of_mem_K w hg (K_ex h t), ← kA_mul_of_mem_K w (K_ex (Cg_skew hg h) t) hg, ← ex_conj]; simp
  rw [e] at a
  exact Mf_unique a b
theorem sI_mul_Dq_comm {X : Mx N} (h : Xᴴ = -X) : sI w * CompactActionDerivExtended w X = CompactActionDerivExtended w X * sI w := by
  have a : HasEntrywiseDerivAt (fun t => sI w * kA w ((SymmetricComplexGL N).ex (gZ X) t)) (sI w * CompactActionDerivExtended w X) 0 := (hkq w h).mulL _
  have b : HasEntrywiseDerivAt (fun t => kA w ((SymmetricComplexGL N).ex (gZ X) t) * sI w) (CompactActionDerivExtended w X * sI w) 0 := (hkq w h).mulR _
  have e : (fun t => sI w * kA w ((SymmetricComplexGL N).ex (gZ X) t)) = fun t => kA w ((SymmetricComplexGL N).ex (gZ X) t) * sI w := funext fun t =>
    (ChainKernelIdentities.kA_mul_sI_comm w (K_ex h t)).symm
  rw [e] at a
  exact Mf_unique a b
theorem W_mul_dW (g : GC N) (Z : Mx N) : w.W g * w.dW (gZ Z) = w.dW (gZ (GroupConjMatrix g Z)) * w.W g := by
  have c : ∀ Z : Mx N, HasEntrywiseDerivAt (fun t => w.W ((SymmetricComplexGL N).ex (gZ Z) t)) (w.dW (gZ Z)) 0 := fun Z P Q => by
    have := w.hasDerivAtCoefficient (gZ Z) P Q
    exact this
  have a := Mf_const_mul (w.W g) (c Z)
  have b := Mf_mul_const (w.W g) (c (GroupConjMatrix g Z))
  have e : (fun t => w.W g * w.W ((SymmetricComplexGL N).ex (gZ Z) t)) = fun t => w.W ((SymmetricComplexGL N).ex (gZ (GroupConjMatrix g Z)) t) * w.W g := funext fun t => by
    rw [← map_mul, ← map_mul, ← ex_conj]; simp
  rw [e] at a
  exact Mf_unique a b
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
