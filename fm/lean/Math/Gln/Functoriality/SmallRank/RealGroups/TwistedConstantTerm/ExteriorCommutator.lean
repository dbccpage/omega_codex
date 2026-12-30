import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerData
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange
variable {ι : Type} [Fintype ι] [LinearOrder ι]
theorem dLam_add (a b : Matrix ι ι ℂ) : dLam (a + b) = dLam a + dLam b := by
  simp only [dLam, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
theorem dLam_smul (c : ℂ) (a : Matrix ι ι ℂ) : dLam (c • a) = c • dLam a := by
  simp only [dLam, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
theorem dLam_zero : dLam (0 : Matrix ι ι ℂ) = 0 := by simp [dLam]
theorem dLam_sum {J : Type} (s : Finset J) (c : J → ℂ) (a : J → Matrix ι ι ℂ) :
    dLam (∑ j ∈ s, c j • a j) = ∑ j ∈ s, c j • dLam (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dLam_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, dLam_add, dLam_smul, ih]
theorem dLam_sub (a b : Matrix ι ι ℂ) : dLam (a - b) = dLam a - dLam b := by
  simp only [dLam, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
theorem sum_eps_mul_dLam_eq_zero_of_symm (B : ι → Matrix ι ι ℂ) (h : ∀ i j k, B i j k = B j i k) : ∑ i, eps ℂ i * dLam (B i) = 0 := by
  have e : ∑ i, eps ℂ i * dLam (B i) = ∑ i, ∑ j, ∑ k, B i j k • (eps ℂ i * eps ℂ j * (eps ℂ k)ᵀ) := by
    simp only [dLam, Finset.mul_sum, mul_smul_comm, mul_assoc]
  have e2 : ∑ i, ∑ j, ∑ k, B i j k • (eps ℂ i * eps ℂ j * (eps ℂ k)ᵀ) =
      -∑ i, ∑ j, ∑ k, B i j k • (eps ℂ i * eps ℂ j * (eps ℂ k)ᵀ) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have a : eps ℂ j * eps ℂ i = -(eps ℂ i * eps ℂ j) := eq_neg_of_add_eq_zero_left (eps_eps j i)
    rw [h j i k, a]; simp
  rw [e]
  have h2 : (2 : ℂ) • (∑ i, ∑ j, ∑ k, B i j k • (eps ℂ i * eps ℂ j * (eps ℂ k)ᵀ)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [e2]; simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
theorem dLam_comm_chevalleyEilenberg_sum (T : Matrix ι ι ℂ) (b : ι → Matrix ι ι ℂ)
    (h : ∀ i j k, ∑ l, T i l * (b l j k - b j l k) + ∑ l, T j l * (b i l k - b l i k) - ∑ l, (b i j l - b j i l) * T l k = 0) :
    dLam T * ∑ i, eps ℂ i * dLam (b i) = (∑ i, eps ℂ i * dLam (b i)) * dLam T := by
  set B : ι → Matrix ι ι ℂ := fun i => (∑ l, T i l • b l) + (T * b i - b i * T) with hB
  have s : ∀ i j k, B i j k = B j i k := fun i j k => by
    have := h i j k
    simp only [hB, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at this
    linear_combination this
  have e : dLam T * ∑ i, eps ℂ i * dLam (b i) - (∑ i, eps ℂ i * dLam (b i)) * dLam T = ∑ i, eps ℂ i * dLam (B i) := by
    have e1 : ∀ i, dLam T * (eps ℂ i * dLam (b i)) - eps ℂ i * dLam (b i) * dLam T =
        (∑ l, T l i • eps ℂ l) * dLam (b i) + eps ℂ i * dLam (T * b i - b i * T) := fun i => by
      rw [← dLam_eps, ← dLam_commutator, ]; noncomm_ring
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib]
    simp only [hB]
    have e2 : ∀ i, dLam ((∑ l, T i l • b l) + (T * b i - b i * T)) = (∑ l, T i l • dLam (b l)) + dLam (T * b i - b i * T) := fun i => by
      rw [← dLam_sum]
      simp only [dLam, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [e2, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    rw [Finset.sum_comm]
  rw [sum_eps_mul_dLam_eq_zero_of_symm B s] at e
  exact sub_eq_zero.1 e
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy
variable {N : ℕ} (I : Finset ℕ) (d : Fin N → ℝ)
def xiM (d : Fin N → ℝ) : Mx N := diagonal fun a => (d a : ℂ)
theorem xiM_conjTranspose : (xiM d)ᴴ = xiM d := by
  ext a b; by_cases h : a = b <;> simp [xiM, diagonal_apply, conjTranspose_apply, h, Ne.symm]
def bX (X : Mx N) : Matrix (ιP N) (ιP N) ℝ := of fun i j => ip (HermitianBasisMatrix₂ i) (X * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * X)
def HermitianBasisMatrix : Matrix (ιP N) (ιP N) ℝ := of fun i j => ip (HermitianBasisMatrix₂ i) (Tm I d (HermitianBasisMatrix₂ j))
def bi (i : ιP N) : Matrix (ιP N) (ιP N) ℝ := bX (CompactPart I (HermitianBasisMatrix₂ i))
theorem ip_Tm_symm {Y V : Mx N} (hY : Yᴴ = Y) (hV : Vᴴ = V) : ip Y (Tm I d V) = ip V (Tm I d Y) := by
  rw [ip_eq_re_trace_of_hermitian hY, ip_eq_re_trace_of_hermitian hV]
  congr 1
  simp only [trace, diag, mul_apply, Tm, cm, CompactPart, mU, strictBlockLowerPart, Matrix.sub_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy (bk I a) (bk I b) with h | h | h
  · simp [h, h.ne, h.not_gt]; ring
  · simp [h]
  · simp [h, h.ne', h.not_gt]; ring
theorem Tt_symm : (HermitianBasisMatrix I d)ᵀ = HermitianBasisMatrix I d := by
  ext i j; exact ip_Tm_symm I d (hermitian_conjTranspose_Yv j) (hermitian_conjTranspose_Yv i)
theorem transpose_bX (X : Mx N) : (bX X)ᵀ = -bX X := by
  ext i j
  simp only [bX, transpose_apply, of_apply, Matrix.neg_apply]
  rw [ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv j), ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv i), ← Complex.neg_re, ← trace_neg]
  congr 1
  have a : (HermitianBasisMatrix₂ j * (X * HermitianBasisMatrix₂ i)).trace = (HermitianBasisMatrix₂ i * (HermitianBasisMatrix₂ j * X)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  have b : (HermitianBasisMatrix₂ j * (HermitianBasisMatrix₂ i * X)).trace = (HermitianBasisMatrix₂ i * (X * HermitianBasisMatrix₂ j)).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, trace_mul_comm]
  simp only [mul_sub, trace_sub, trace_neg, a, b]; ring
theorem sum_Tt_smul_Yv_eq_Tm (hd : ∀ a b, bk I a = bk I b → d a = d b) (j : ιP N) : ∑ i, HermitianBasisMatrix I d i j • HermitianBasisMatrix₂ i = Tm I d (HermitianBasisMatrix₂ j) :=
  sum_ip_smul_Yv_of_hermitian (Tm_hermitian I d hd (hermitian_conjTranspose_Yv j))
def XoL : Mx N →ₗ[ℝ] Mx N where
  toFun := CompactPart I
  map_add' := Xo_map_add I
  map_smul' c Y := by rw [RingHom.id_apply, ← Complex.coe_smul, Xo_map_smul, Complex.coe_smul]
def ZoL : Mx N →ₗ[ℝ] Mx N where
  toFun := ParabolicPart I
  map_add' := Zo_map_add I
  map_smul' c Y := by rw [RingHom.id_apply, ← Complex.coe_smul, Zo_map_smul, Complex.coe_smul]
def bXLinearMap : Mx N →ₗ[ℝ] Matrix (ιP N) (ιP N) ℝ where
  toFun := bX
  map_add' A B := by
    ext i j; simp only [bX, of_apply, Matrix.add_apply, add_mul, mul_add]
    rw [← realTraceInner_add_right]; congr 1; abel
  map_smul' c A := by
    ext i j; simp only [bX, of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← realTraceInner_smul_right]; congr 1
    simp only [smul_sub, Matrix.smul_mul, Matrix.mul_smul]
def cf (V : Mx N) (i : ιP N) : ℝ := ip (HermitianBasisMatrix₂ i) V
theorem bX_sum_smul_Xv (c : ιK N → ℝ) : bX (∑ a, c a • SkewHermitianBasisMatrix a) = ∑ a, c a • cc a := by
  have : bX (∑ a, c a • SkewHermitianBasisMatrix a) = bXLinearMap (∑ a, c a • SkewHermitianBasisMatrix a) := rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]; rfl
theorem sum_ip_smul_eq_bX {X : Mx N} (h : Xᴴ = -X) : ∑ a, ip (SkewHermitianBasisMatrix a) X • (SymmetricComplexGL N).c a = bX X := by
  conv_rhs => rw [← sum_ip_smul_Xv_of_skewHermitian h]
  rw [bX_sum_smul_Xv]; rfl
def ChevalleyEilenbergTerm : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ := -∑ i, eps ℂ i * dLam ((bi I i).map Complex.ofReal)
def ih (d : Fin N → ℝ) : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ := ∑ i, (cf (xiM d) i : ℂ) • (eps ℂ i)ᵀ
theorem eps_ih (i : ιP N) : eps ℂ i * ih d + ih d * eps ℂ i = (cf (xiM d) i : ℂ) • 1 := by
  simp only [ih, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, eps_iota]
  simp
theorem map_tr (b : Matrix (ιP N) (ιP N) ℝ) : (b.map Complex.ofReal)ᵀ = bᵀ.map Complex.ofReal := rfl
theorem dLam_neg (a : Matrix (ιP N) (ιP N) ℂ) : dLam (-a) = -dLam a := by
  have := dLam_smul (-1 : ℂ) a; simpa using this
theorem dLam_skew_commutator_eps_transpose (b : Matrix (ιP N) (ιP N) ℝ) (hb : bᵀ = -b) (j : ιP N) :
    dLam (b.map Complex.ofReal) * (eps ℂ j)ᵀ - (eps ℂ j)ᵀ * dLam (b.map Complex.ofReal) = ∑ l, (b l j : ℂ) • (eps ℂ l)ᵀ := by
  have h := congrArg transpose (dLam_eps (b.map Complex.ofReal) j)
  have e : (dLam (b.map Complex.ofReal))ᵀ = -dLam (b.map Complex.ofReal) := by
    rw [← dLam_transpose, map_tr, hb, ← dLam_neg]; congr 1
    ext; simp
  simp only [transpose_sub, transpose_mul, e, transpose_sum, transpose_smul, map_apply] at h
  rw [← h]; simp; abel
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy
variable {N : ℕ} (I : Finset ℕ) (d : Fin N → ℝ)
theorem ip_neg_right_eq_neg (X Y : Mx N) : ip X (-Y) = -ip X Y := by
  have := realTraceInner_smul_right (-1) X Y; simpa using this
theorem Xo_xiM_eq_zero : CompactPart I (xiM d) = 0 := by
  ext a b
  simp only [CompactPart, strictBlockLowerPart, mU, xiM, Matrix.sub_apply, of_apply, Matrix.zero_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [diagonal_apply_ne _ h]
theorem Zo_xiM_eq_self : ParabolicPart I (xiM d) = xiM d := by
  have := Zo_add_Xo I (xiM d); rwa [Xo_xiM_eq_zero, add_zero] at this
theorem xi_exp : ∑ i, cf (xiM d) i • HermitianBasisMatrix₂ i = xiM d := sum_ip_smul_Yv_of_hermitian (xiM_conjTranspose d)
theorem bi_sum : ∑ i, cf (xiM d) i • bi I i = 0 := by
  have : ∑ i, cf (xiM d) i • bi I i = bXLinearMap (XoL I (∑ i, cf (xiM d) i • HermitianBasisMatrix₂ i)) := by
    simp only [map_sum, map_smul]; rfl
  rw [this, xi_exp]
  show bX (CompactPart I (xiM d)) = 0
  rw [Xo_xiM_eq_zero]; ext i j; simp [bX, ip]
theorem beta (i l : ιP N) : ∑ j, bi I i l j * cf (xiM d) j = -HermitianBasisMatrix I d l i := by
  have e : ∑ j, cf (xiM d) j • (CompactPart I (HermitianBasisMatrix₂ i) * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * CompactPart I (HermitianBasisMatrix₂ i)) = -Tm I d (HermitianBasisMatrix₂ i) := by
    have h1 : ∑ j, cf (xiM d) j • (CompactPart I (HermitianBasisMatrix₂ i) * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * CompactPart I (HermitianBasisMatrix₂ i)) =
        CompactPart I (HermitianBasisMatrix₂ i) * (∑ j, cf (xiM d) j • HermitianBasisMatrix₂ j) - (∑ j, cf (xiM d) j • HermitianBasisMatrix₂ j) * CompactPart I (HermitianBasisMatrix₂ i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, xi_exp, Tm, cm_eq]; simp only [xiM]; abel
  simp only [HermitianBasisMatrix, of_apply, bi, bX]
  rw [← ip_neg_right_eq_neg , ← e, realTraceInner_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realTraceInner_smul_right, mul_comm]
def BracketLinearLeft (V : Mx N) : Mx N →ₗ[ℝ] Mx N where
  toFun Y := Br I Y V
  map_add' A B := by simp only [Br, Xo_map_add]; noncomm_ring
  map_smul' c A := by
    have : CompactPart I (c • A) = c • CompactPart I A := map_smul (XoL I) c A
    simp only [Br, this, RingHom.id_apply, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
def BracketLinearRight (Y : Mx N) : Mx N →ₗ[ℝ] Mx N where
  toFun V := Br I Y V
  map_add' A B := by simp only [Br, Xo_map_add]; noncomm_ring
  map_smul' c A := by
    have : CompactPart I (c • A) = c • CompactPart I A := map_smul (XoL I) c A
    simp only [Br, this, RingHom.id_apply, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
theorem coeff_sub_eq_inner_hermitianBracket (i j k : ιP N) : bi I i j k - bi I j i k = ip (HermitianBasisMatrix₂ k) (Br I (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ j)) := by
  simp only [bi, bX, of_apply, Br]
  rw [ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv j), ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv i), ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv k), ← Complex.sub_re]
  congr 1
  generalize CompactPart I (HermitianBasisMatrix₂ i) = A, CompactPart I (HermitianBasisMatrix₂ j) = B
  have h : ∀ P Q R : Mx N, (P * (Q * R)).trace = (R * (P * Q)).trace := fun P Q R => by
    rw [← mul_assoc, trace_mul_comm]
  have h2 : ∀ P Q R : Mx N, (P * (Q * R)).trace = (Q * (R * P)).trace := fun P Q R => by
    rw [trace_mul_comm, mul_assoc]
  simp only [mul_sub, trace_sub, h (HermitianBasisMatrix₂ j) A (HermitianBasisMatrix₂ k), h2 (HermitianBasisMatrix₂ j) (HermitianBasisMatrix₂ k) A, h (HermitianBasisMatrix₂ i) B (HermitianBasisMatrix₂ k), h2 (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ k) B]
  ring
variable (hd : ∀ a b, bk I a = bk I b → d a = d b)
include hd
theorem chevalleyEilenberg_coeff_identity_real (i j k : ιP N) :
    ∑ l, HermitianBasisMatrix I d i l * (bi I l j k - bi I j l k) + ∑ l, HermitianBasisMatrix I d j l * (bi I i l k - bi I l i k)
      - ∑ l, (bi I i j l - bi I j i l) * HermitianBasisMatrix I d l k = 0 := by
  have sym : ∀ a b, HermitianBasisMatrix I d a b = HermitianBasisMatrix I d b a := fun a b => congrFun (congrFun (Tt_symm I d) b) a
  have hB := Br_hermitian I d hd (hermitian_conjTranspose_Yv i) (hermitian_conjTranspose_Yv j)
  have e1 : ∑ l, HermitianBasisMatrix I d i l * (bi I l j k - bi I j l k) = ip (HermitianBasisMatrix₂ k) (Br I (Tm I d (HermitianBasisMatrix₂ i)) (HermitianBasisMatrix₂ j)) := by
    rw [← sum_Tt_smul_Yv_eq_Tm I d hd i]
    have : Br I (∑ l, HermitianBasisMatrix I d l i • HermitianBasisMatrix₂ l) (HermitianBasisMatrix₂ j) = ∑ l, HermitianBasisMatrix I d l i • Br I (HermitianBasisMatrix₂ l) (HermitianBasisMatrix₂ j) := by
      have h2 := map_sum (BracketLinearLeft I (HermitianBasisMatrix₂ j)) (fun l => HermitianBasisMatrix I d l i • HermitianBasisMatrix₂ l) Finset.univ
      simp only [map_smul] at h2
      exact h2
    rw [this, realTraceInner_sum_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [realTraceInner_smul_right, coeff_sub_eq_inner_hermitianBracket, sym]
  have e2 : ∑ l, HermitianBasisMatrix I d j l * (bi I i l k - bi I l i k) = ip (HermitianBasisMatrix₂ k) (Br I (HermitianBasisMatrix₂ i) (Tm I d (HermitianBasisMatrix₂ j))) := by
    rw [← sum_Tt_smul_Yv_eq_Tm I d hd j]
    have : Br I (HermitianBasisMatrix₂ i) (∑ l, HermitianBasisMatrix I d l j • HermitianBasisMatrix₂ l) = ∑ l, HermitianBasisMatrix I d l j • Br I (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ l) := by
      have h2 := map_sum (BracketLinearRight I (HermitianBasisMatrix₂ i)) (fun l => HermitianBasisMatrix I d l j • HermitianBasisMatrix₂ l) Finset.univ
      simp only [map_smul] at h2
      exact h2
    rw [this, realTraceInner_sum_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [realTraceInner_smul_right, coeff_sub_eq_inner_hermitianBracket, sym]
  have e3 : ∑ l, (bi I i j l - bi I j i l) * HermitianBasisMatrix I d l k = ip (HermitianBasisMatrix₂ k) (Tm I d (Br I (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ j))) := by
    rw [ip_Tm_symm I d (hermitian_conjTranspose_Yv k) hB, realTraceInner_comm, ← sum_Tt_smul_Yv_eq_Tm I d hd k]
    have : ip (∑ l, HermitianBasisMatrix I d l k • HermitianBasisMatrix₂ l) (Br I (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ j)) = ip (Br I (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ j)) (∑ l, HermitianBasisMatrix I d l k • HermitianBasisMatrix₂ l) := realTraceInner_comm _ _
    rw [this, realTraceInner_sum_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [realTraceInner_smul_right, coeff_sub_eq_inner_hermitianBracket, realTraceInner_comm, mul_comm]
  rw [e1, e2, e3, Tm_Br_leibniz I d hd (hermitian_conjTranspose_Yv i) (hermitian_conjTranspose_Yv j), realTraceInner_add_right]; ring
theorem dLam_comm_chevalleyEilenbergTerm : dLam ((HermitianBasisMatrix I d).map Complex.ofReal) * ChevalleyEilenbergTerm I = ChevalleyEilenbergTerm I * dLam ((HermitianBasisMatrix I d).map Complex.ofReal) := by
  have := dLam_comm_chevalleyEilenberg_sum ((HermitianBasisMatrix I d).map Complex.ofReal) (fun i => (bi I i).map Complex.ofReal) fun i j k => by
    have := congrArg Complex.ofReal (chevalleyEilenberg_coeff_identity_real I d hd i j k)
    push_cast at this
    simpa only [map_apply] using this
  rw [ChevalleyEilenbergTerm, mul_neg, neg_mul, this]
omit hd in
theorem chevalleyEilenbergTerm_anticommutator_ih : ChevalleyEilenbergTerm I * ih d + ih d * ChevalleyEilenbergTerm I = dLam ((HermitianBasisMatrix I d).map Complex.ofReal) := by
  have key : ∀ i, eps ℂ i * dLam ((bi I i).map Complex.ofReal) * ih d + ih d * (eps ℂ i * dLam ((bi I i).map Complex.ofReal)) =
      (cf (xiM d) i : ℂ) • dLam ((bi I i).map Complex.ofReal) - ∑ l, (HermitianBasisMatrix I d i l : ℂ) • (eps ℂ i * (eps ℂ l)ᵀ) := fun i => by
    set D := dLam ((bi I i).map Complex.ofReal)
    have c : D * ih d - ih d * D = -∑ l, (HermitianBasisMatrix I d i l : ℂ) • (eps ℂ l)ᵀ := by
      simp only [ih, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub]
      have : ∀ j, D * (eps ℂ j)ᵀ - (eps ℂ j)ᵀ * D = _ := fun j => dLam_skew_commutator_eps_transpose (bi I i) (transpose_bX _) j
      simp only [this, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, ← neg_smul]
      congr 1
      have b := congrArg Complex.ofReal (beta I d i l)
      have sy := congrFun (congrFun (Tt_symm I d) i) l
      simp only [transpose_apply] at sy
      rw [sy] at b
      push_cast at b
      simpa [mul_comm] using b
    have e : eps ℂ i * D * ih d + ih d * (eps ℂ i * D) = (eps ℂ i * ih d + ih d * eps ℂ i) * D + eps ℂ i * (D * ih d - ih d * D) := by
      noncomm_ring
    rw [e, eps_ih, c, smul_mul_assoc, one_mul, mul_neg, Finset.mul_sum]
    simp only [mul_smul_comm, sub_eq_add_neg]
  have e0 : ∑ i, (cf (xiM d) i : ℂ) • dLam ((bi I i).map Complex.ofReal) = 0 := by
    rw [← dLam_sum]
    have : ∑ i, (cf (xiM d) i : ℂ) • (bi I i).map Complex.ofReal = (∑ i, cf (xiM d) i • bi I i).map Complex.ofReal := by
      ext p q; simp [Matrix.sum_apply]
    rw [this, bi_sum]
    simp [dLam]
  rw [ChevalleyEilenbergTerm, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, ← neg_add, ← Finset.sum_add_distrib]
  simp only [key, Finset.sum_sub_distrib, e0, zero_sub, neg_neg]
  rfl
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂
variable {N : ℕ} (I : Finset ℕ) (d : Fin N → ℝ) {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
abbrev ExteriorEndMatrix (N : ℕ) := Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ
def kl (δ : Type) [Fintype δ] [DecidableEq δ] (M : Matrix δ δ ℂ) : ExteriorEndMatrix N →+ CochainMatrix N δ where
  toFun A := A ⊗ₖ M
  map_zero' := by ext; simp [kroneckerMap_apply]
  map_add' A B := by ext; simp [kroneckerMap_apply, add_mul]
def kr (δ : Type) [Fintype δ] [DecidableEq δ] (A : ExteriorEndMatrix N) : Matrix δ δ ℂ →+ CochainMatrix N δ where
  toFun M := A ⊗ₖ M
  map_zero' := by ext; simp [kroneckerMap_apply]
  map_add' M M' := by ext; simp [kroneckerMap_apply, mul_add]
theorem kl_ap (M : Matrix δ δ ℂ) (A : ExteriorEndMatrix N) : kl δ M A = A ⊗ₖ M := rfl
theorem kr_apply₂ (M : Matrix δ δ ℂ) (A : ExteriorEndMatrix N) : kr δ A M = A ⊗ₖ M := rfl
def CompactDerivAlongBasis (i : ιP N) : CochainMatrix N δ := CompactActionDeriv w (gZ (CompactPart I (HermitianBasisMatrix₂ i))) fun a => ip (SkewHermitianBasisMatrix a) (CompactPart I (HermitianBasisMatrix₂ i))
def ExteriorCoefficientSum : CochainMatrix N δ := ∑ i, eps ℂ i ⊗ₖ w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i)))
def LeftZeroOrderTerm : CochainMatrix N δ := ∑ i, (-(e1 i * CompactDerivAlongBasis I w i) + eW w i)
def c0 : CochainMatrix N δ := dLam ((HermitianBasisMatrix I d).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) + oK (w.dW (gZ (xiM d)))
def io (δ : Type) [Fintype δ] [DecidableEq δ] : CochainMatrix N δ := ih d ⊗ₖ (1 : Matrix δ δ ℂ)
theorem Dx_eq_kronecker_add_oK (i : ιP N) : CompactDerivAlongBasis I w i = dLam ((bi I i).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) + oK (w.dW (gZ (CompactPart I (HermitianBasisMatrix₂ i)))) := by
  rw [CompactDerivAlongBasis, CompactActionDeriv, bi, ← sum_ip_smul_eq_bX (Xo_skewHermitian I (hermitian_conjTranspose_Yv i))]
theorem dW_sub_dW_Xo_eq_dW_Zo (i : ιP N) : w.dW ((SymmetricComplexGL N).Y i) - w.dW (gZ (CompactPart I (HermitianBasisMatrix₂ i))) = w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i))) := by
  have e : ParabolicPart I (HermitianBasisMatrix₂ i) = HermitianBasisMatrix₂ i - CompactPart I (HermitianBasisMatrix₂ i) := eq_sub_of_add_eq (Zo_add_Xo I _)
  have := map_sub (dWRealLinear w) (HermitianBasisMatrix₂ i) (CompactPart I (HermitianBasisMatrix₂ i))
  rw [e]; exact this.symm
theorem CL_eq_kronecker_add : LeftZeroOrderTerm I w = (ChevalleyEilenbergTerm I : ExteriorEndMatrix N) ⊗ₖ (1 : Matrix δ δ ℂ) + ExteriorCoefficientSum I w := by
  have : (ChevalleyEilenbergTerm I : ExteriorEndMatrix N) ⊗ₖ (1 : Matrix δ δ ℂ) = -∑ i, (eps ℂ i * dLam ((bi I i).map Complex.ofReal)) ⊗ₖ (1 : Matrix δ δ ℂ) := by
    rw [ChevalleyEilenbergTerm, ← kl_ap, map_neg, map_sum]; rfl
  rw [this, LeftZeroOrderTerm, ExteriorCoefficientSum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Dx_eq_kronecker_add_oK, e1, eW, ← dW_sub_dW_Xo_eq_dW_Zo I w i, mul_add, ← mul_kronecker_mul, oK, ← mul_kronecker_mul]
  simp only [mul_one, one_mul]
  ext p q; simp [kroneckerMap_apply, Matrix.add_apply, mul_sub]; ring
theorem e1_anticommutator_io (i : ιP N) : e1 i * io d δ + io d δ * e1 i = (cf (xiM d) i : ℂ) • (1 : CochainMatrix N δ) := by
  simp only [e1, io, ← mul_kronecker_mul, mul_one]
  rw [← kl_ap, ← kl_ap, ← map_add, eps_ih, kl_ap, smul_kronecker, one_kronecker_one]
theorem sum_smul_dW_Zo_eq_dW_xiM : ∑ i, (cf (xiM d) i : ℂ) • w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i))) = w.dW (gZ (xiM d)) := by
  have h := map_sum (dWRealLinear w ∘ₗ ZoL I) (fun i => cf (xiM d) i • HermitianBasisMatrix₂ i) Finset.univ
  rw [xi_exp] at h
  simp only [map_smul] at h
  have h2 : (dWRealLinear w ∘ₗ ZoL I) (xiM d) = w.dW (gZ (xiM d)) := by
    show w.dW (gZ (ParabolicPart I (xiM d))) = _
    rw [Zo_xiM_eq_self]
  rw [← h2, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.coe_smul]; rfl
theorem CW_io_anticommutator : ExteriorCoefficientSum I w * io d δ + io d δ * ExteriorCoefficientSum I w = oK (w.dW (gZ (xiM d))) := by
  have e : ∀ i, (eps ℂ i ⊗ₖ w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i)))) * io d δ + io d δ * (eps ℂ i ⊗ₖ w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i)))) =
      (cf (xiM d) i : ℂ) • oK (w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i)))) := fun i => by
    simp only [io, ← mul_kronecker_mul, mul_one, one_mul]
    rw [← kl_ap, ← kl_ap, ← map_add, eps_ih, kl_ap, smul_kronecker]; rfl
  rw [ExteriorCoefficientSum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => e i, ← sum_smul_dW_Zo_eq_dW_xiM I d w]
  simp only [oK]
  rw [← kr_apply₂, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kr_apply₂, kronecker_smul]
theorem CL_anticommutator_io : LeftZeroOrderTerm I w * io d δ + io d δ * LeftZeroOrderTerm I w = c0 I d w := by
  have : ((ChevalleyEilenbergTerm I : ExteriorEndMatrix N) ⊗ₖ (1 : Matrix δ δ ℂ)) * io d δ + io d δ * ((ChevalleyEilenbergTerm I : ExteriorEndMatrix N) ⊗ₖ (1 : Matrix δ δ ℂ)) =
      dLam ((HermitianBasisMatrix I d).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) := by
    simp only [io, ← mul_kronecker_mul, mul_one]
    rw [← kl_ap, ← kl_ap, ← map_add, chevalleyEilenbergTerm_anticommutator_ih, kl_ap]
  rw [CL_eq_kronecker_add, add_mul, mul_add, c0, ← CW_io_anticommutator I d w, ← this]; abel
theorem oK_comm_kronecker_one (A : ExteriorEndMatrix N) (M : Matrix δ δ ℂ) : oK M * (A ⊗ₖ (1 : Matrix δ δ ℂ)) = (A ⊗ₖ (1 : Matrix δ δ ℂ)) * oK M := by
  simp only [oK, ← mul_kronecker_mul, mul_one, one_mul]
theorem c0_comm_CL (hd : ∀ a b, bk I a = bk I b → d a = d b) : c0 I d w * LeftZeroOrderTerm I w = LeftZeroOrderTerm I w * c0 I d w := by
  set T := dLam ((HermitianBasisMatrix I d).map Complex.ofReal) with hT
  set M := w.dW (gZ (xiM d)) with hM
  have e1 : (T ⊗ₖ (1 : Matrix δ δ ℂ)) * ((ChevalleyEilenbergTerm I : ExteriorEndMatrix N) ⊗ₖ (1 : Matrix δ δ ℂ)) =
      ((ChevalleyEilenbergTerm I : ExteriorEndMatrix N) ⊗ₖ (1 : Matrix δ δ ℂ)) * (T ⊗ₖ (1 : Matrix δ δ ℂ)) := by
    simp only [← mul_kronecker_mul, dLam_comm_chevalleyEilenbergTerm I d hd, mul_one, hT]
  have e2 : (T ⊗ₖ (1 : Matrix δ δ ℂ)) * ExteriorCoefficientSum I w + oK M * ExteriorCoefficientSum I w = ExteriorCoefficientSum I w * (T ⊗ₖ (1 : Matrix δ δ ℂ)) + ExteriorCoefficientSum I w * oK M := by
    have a : (T ⊗ₖ (1 : Matrix δ δ ℂ)) * ExteriorCoefficientSum I w - ExteriorCoefficientSum I w * (T ⊗ₖ (1 : Matrix δ δ ℂ)) =
        ∑ l, eps ℂ l ⊗ₖ (∑ i, (HermitianBasisMatrix I d l i : ℂ) • w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i)))) := by
      simp only [ExteriorCoefficientSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_kronecker_mul, mul_one, one_mul]
      have : ∀ i, (T * eps ℂ i) ⊗ₖ w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i))) - (eps ℂ i * T) ⊗ₖ w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i))) =
          ∑ l, (HermitianBasisMatrix I d l i : ℂ) • (eps ℂ l ⊗ₖ w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i)))) := fun i => by
        simp only [← kl_ap]
        rw [← map_sub, hT, dLam_eps, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [kl_ap, kl_ap, smul_kronecker]; rfl
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← kr_apply₂, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [kr_apply₂, kronecker_smul]
    have b : oK M * ExteriorCoefficientSum I w - ExteriorCoefficientSum I w * oK M = ∑ l, eps ℂ l ⊗ₖ (w.dW (gZ (cm d (ParabolicPart I (HermitianBasisMatrix₂ l))))) := by
      simp only [ExteriorCoefficientSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, oK, ← mul_kronecker_mul, mul_one, one_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [cm_eq, show diagonal (fun a => (d a : ℂ)) = xiM d from rfl, dW_commutator, ← kr_apply₂, ← kr_apply₂, ← kr_apply₂, map_sub]
    have c : ∀ l, ∑ i, (HermitianBasisMatrix I d l i : ℂ) • w.dW (gZ (ParabolicPart I (HermitianBasisMatrix₂ i))) = -w.dW (gZ (cm d (ParabolicPart I (HermitianBasisMatrix₂ l)))) := fun l => by
      have h := map_sum (dWRealLinear w ∘ₗ ZoL I) (fun i => HermitianBasisMatrix I d i l • HermitianBasisMatrix₂ i) Finset.univ
      rw [sum_Tt_smul_Yv_eq_Tm I d hd] at h
      simp only [map_smul] at h
      have h2 : (dWRealLinear w ∘ₗ ZoL I) (Tm I d (HermitianBasisMatrix₂ l)) = -w.dW (gZ (cm d (ParabolicPart I (HermitianBasisMatrix₂ l)))) := by
        show w.dW (gZ (ParabolicPart I (Tm I d (HermitianBasisMatrix₂ l)))) = _
        rw [Zo_Tm_eq_neg_cm I d hd]
        exact map_neg (dWRealLinear w) _
      rw [← h2, h]
      refine Finset.sum_congr rfl fun i _ => ?_
      have sy := congrFun (congrFun (Tt_symm I d) i) l
      simp only [transpose_apply] at sy
      rw [Complex.coe_smul, sy]; rfl
    have z : ((T ⊗ₖ (1 : Matrix δ δ ℂ)) * ExteriorCoefficientSum I w - ExteriorCoefficientSum I w * (T ⊗ₖ (1 : Matrix δ δ ℂ))) + (oK M * ExteriorCoefficientSum I w - ExteriorCoefficientSum I w * oK M) = 0 := by
      rw [a, b, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [c, ← kr_apply₂, ← kr_apply₂, ← map_add]; simp
    have := sub_eq_zero.2 (rfl : (0 : CochainMatrix N δ) = 0)
    rw [← sub_eq_zero, ← z]; abel
  rw [c0, CL_eq_kronecker_add, add_mul, mul_add, mul_add, add_mul, e1, oK_comm_kronecker_one, ← hT, ← hM]
  rw [show ∀ a b c e : CochainMatrix N δ, a + b + (c + e) = a + c + (b + e) from fun a b c e => by abel, e2]
  simp only [mul_add]
def ev (δ : Type) [Fintype δ] [DecidableEq δ] (V : Mx N) : CochainMatrix N δ := ∑ i, (cf V i : ℂ) • e1 i
theorem coeffMap_add₂ (A B : Mx N) : cf (A + B) = cf A + cf B := funext fun i => realTraceInner_add_right _ _ _
theorem oK_mul_e1_comm (M : Matrix δ δ ℂ) (i : ιP N) : oK M * e1 i = e1 i * oK M := by
  simp only [oK, e1, ← mul_kronecker_mul, mul_one, one_mul]
theorem c0_ev {V : Mx N} (hV : Vᴴ = V) (h0 : CompactPart I V = 0) (hd : ∀ a b, bk I a = bk I b → d a = d b) :
    c0 I d w * ev δ V = ev δ V * c0 I d w := by
  have e : ∀ i, (dLam ((HermitianBasisMatrix I d).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) * e1 i - e1 i * (dLam ((HermitianBasisMatrix I d).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) =
      ∑ l, (HermitianBasisMatrix I d l i : ℂ) • e1 l := fun i => by
    simp only [e1, ← mul_kronecker_mul, mul_one]
    simp only [← kl_ap]
    rw [← map_sub, dLam_eps, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [kl_ap, kl_ap, smul_kronecker]; rfl
  have z : ∀ l, ∑ i, HermitianBasisMatrix I d l i * cf V i = 0 := fun l => by
    have h1 := ip_Tm_symm I d (hermitian_conjTranspose_Yv l) hV
    have h2 : Tm I d V = 0 := by rw [Tm, h0]; ext; simp [cm]
    have h3 : ip V (Tm I d (HermitianBasisMatrix₂ l)) = ∑ i, HermitianBasisMatrix I d i l * cf V i := by
      rw [← sum_Tt_smul_Yv_eq_Tm I d hd l, realTraceInner_sum_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [realTraceInner_smul_right, cf, realTraceInner_comm]
    have h4 : ip (HermitianBasisMatrix₂ l) (0 : Mx N) = 0 := by simp [ip]
    rw [h2, h4] at h1
    have h5 := h1.trans h3
    rw [h5]
    refine Finset.sum_congr rfl fun i _ => ?_
    have sy := congrFun (congrFun (Tt_symm I d) i) l
    simp only [transpose_apply] at sy
    rw [sy]
  have a : (dLam ((HermitianBasisMatrix I d).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) * ev δ V - ev δ V * (dLam ((HermitianBasisMatrix I d).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) = 0 := by
    simp only [ev, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, e, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [smul_smul]
    rw [← Finset.sum_smul]
    have := congrArg Complex.ofReal (z l)
    push_cast at this
    rw [show ∑ i, (cf V i : ℂ) * (HermitianBasisMatrix I d l i : ℂ) = 0 by simpa [mul_comm] using this, zero_smul]
  have b : oK (w.dW (gZ (xiM d))) * ev δ V = ev δ V * oK (w.dW (gZ (xiM d))) := by
    simp only [ev, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, oK_mul_e1_comm]
  rw [c0, add_mul, mul_add, b, sub_eq_zero.1 a]
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
