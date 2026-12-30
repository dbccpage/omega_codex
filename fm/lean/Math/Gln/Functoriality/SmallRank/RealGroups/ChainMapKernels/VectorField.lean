import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.KoszulComplex
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
namespace ChainKernelIdentities
def cj (h : GC N → CochainMatrix N δ) (j : Sy.ιP N) (x : GC N) : ℂ := (sI w * (e1 j * h x)).trace
def psi (h : GC N → CochainMatrix N δ) (y : GC N) : Matrix (Fin N) (Fin N) ℂ := -∑ j, cj w h j (AntidiagonalPermGL N * y) • ((SymmetricComplexGL N).Y j).1
theorem Y_herm (i : Sy.ιP N) : (((SymmetricComplexGL N).Y i).1)ᴴ = ((SymmetricComplexGL N).Y i).1 := Sy.hermitian_conjTranspose_Yv i
theorem trace_cartanBasis_mul (i j : Sy.ιP N) : (((SymmetricComplexGL N).Y i).1 * ((SymmetricComplexGL N).Y j).1).trace = if i = j then 1 else 0 := by
  have hi := Y_herm i
  have hj := Y_herm j
  have c : (starRingEnd ℂ) (((SymmetricComplexGL N).Y i).1 * ((SymmetricComplexGL N).Y j).1).trace = (((SymmetricComplexGL N).Y i).1 * ((SymmetricComplexGL N).Y j).1).trace := by
    have := trace_conjTranspose (((SymmetricComplexGL N).Y i).1 * ((SymmetricComplexGL N).Y j).1)
    rw [conjTranspose_mul, hi, hj, trace_mul_comm] at this
    exact this.symm
  have im0 := Complex.conj_eq_iff_im.1 c
  have o : (((SymmetricComplexGL N).Y i).1 * ((SymmetricComplexGL N).Y j).1).trace.re = if i = j then 1 else 0 := by
    have := Sy.ip_Yv_Yv_orthonormal i j
    rw [Sy.ip, Sy.hermitian_conjTranspose_Yv i] at this
    exact this
  apply Complex.ext
  · rw [o]; split_ifs <;> simp
  · rw [im0]; split_ifs <;> simp
theorem tr_psi (h : GC N → CochainMatrix N δ) (i : Sy.ιP N) (y : GC N) :
    (((SymmetricComplexGL N).Y i).1 * psi w h y).trace = -cj w h i (AntidiagonalPermGL N * y) := by
  simp only [psi, mul_neg, trace_neg, Finset.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, trace_cartanBasis_mul, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem J_mul (M : Matrix (Fin N) (Fin N) ℂ) : (AntidiagonalPermGL N).val * M = M.submatrix Fin.revPerm id :=
  PEquiv.toMatrix_toPEquiv_mul _ _
theorem mul_J (M : Matrix (Fin N) (Fin N) ℂ) : M * (AntidiagonalPermGL N).val = M.submatrix id Fin.revPerm.symm :=
  PEquiv.mul_toMatrix_toPEquiv _ _
theorem JJm (M : Matrix (Fin N) (Fin N) ℂ) : (AntidiagonalPermGL N).val * ((AntidiagonalPermGL N).val * M) = M := by
  rw [J_mul, J_mul]; ext a b; simp
theorem twistElement_mul_self : AntidiagonalPermGL N * AntidiagonalPermGL N = 1 := Units.ext (by simpa using JJm (1 : Matrix (Fin N) (Fin N) ℂ))
theorem twistElement_inv : (AntidiagonalPermGL N)⁻¹ = AntidiagonalPermGL N := inv_eq_of_mul_eq_one_left twistElement_mul_self
theorem reversal_eq_antidiagonalPermGL_conj (x : GC N) : rvE x = AntidiagonalPermGL N * x * AntidiagonalPermGL N := Units.ext (by
  show reindexAlgEquiv ℂ ℂ (Fin.revPerm : Equiv.Perm (Fin N)) x.val = (AntidiagonalPermGL N).val * x.val * (AntidiagonalPermGL N).val
  rw [J_mul, mul_J]; ext a b; simp [reindexAlgEquiv])
theorem inv_theta_exp_eq_antidiagonalPermGL_conj (i : Sy.ιP N) (t : ℝ) : (thJ ((SymmetricComplexGL N).ex ((SymmetricComplexGL N).Y i) t))⁻¹ = AntidiagonalPermGL N * (SymmetricComplexGL N).ex ((SymmetricComplexGL N).Y i) t * AntidiagonalPermGL N := by
  have e : ((SymmetricComplexGL N).θ ((SymmetricComplexGL N).ex ((SymmetricComplexGL N).Y i) t))⁻¹ = (SymmetricComplexGL N).ex ((SymmetricComplexGL N).Y i) t := by
    rw [(SymmetricComplexGL N).θY, show (SymmetricComplexGL N).s = -1 from rfl, ex_neg' (L := (SymmetricComplexGL N).toLG)]
    simp
  rw [thJ, ← map_inv, e, reversal_eq_antidiagonalPermGL_conj]
theorem twistedDeriv_comp_antidiagonalPermGL (φ : GC N → ℂ) (i : Sy.ιP N) (m : GC N) :
    twJ ((SymmetricComplexGL N).Y i) (fun y => φ (AntidiagonalPermGL N * y)) m = twC ((SymmetricComplexGL N).Y i) φ (AntidiagonalPermGL N * m) := by
  simp only [twJ, twC]
  congr 1; funext t; congr 1
  rw [inv_theta_exp_eq_antidiagonalPermGL_conj]; simp only [← mul_assoc, twistElement_mul_self, one_mul]
theorem twistedDeriv_neg (Z : (SymmetricComplexGL N).g) (φ : GC N → ℂ) (x : GC N) : twC Z (fun y => -φ y) x = -twC Z φ x := by
  simp only [twC]; exact deriv.fun_neg
theorem divergence_vectorField_eq_neg_sum (h : GC N → CochainMatrix N δ) (m : GC N) : dv (psi w h) m = -∑ i, twC ((SymmetricComplexGL N).Y i) (cj w h i) (AntidiagonalPermGL N * m) := by
  simp only [dv, tr_psi]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twistedDeriv_comp_antidiagonalPermGL (fun x => -cj w h i x), twistedDeriv_neg]
theorem main_eq {h : GC N → CochainMatrix N δ} (hk : Ker w h) (hd : LowersDegreeByOne h) (m : GC N) : fk w (dK w 1 h) (AntidiagonalPermGL N * m) = dv (psi w h) m := by
  rw [divergence_vectorField_eq_neg_sum, nullHomotopicTwistedDivergence_holds w h hk hd]; rfl
theorem Pp_empty_of_hermitian {A : Matrix (Fin N) (Fin N) ℂ} (hA : Aᴴ = A) : IsHermitianBlockOrthogonal ∅ A :=
  ⟨hA, fun a b h => absurd (by simp [bk]) h, fun c hc => by
    have : c = 0 := by simpa using hc
    subst this; simp⟩
theorem psi_val (h : GC N → CochainMatrix N δ) (y : GC N) : ∃ A A', IsHermitianBlockOrthogonal ∅ A ∧ IsHermitianBlockOrthogonal ∅ A' ∧ psi w h y = A + Complex.I • A' := by
  refine ⟨-∑ j, ((cj w h j (AntidiagonalPermGL N * y)).re : ℂ) • ((SymmetricComplexGL N).Y j).1, -∑ j, ((cj w h j (AntidiagonalPermGL N * y)).im : ℂ) • ((SymmetricComplexGL N).Y j).1,
    Pp_empty_of_hermitian ?_, Pp_empty_of_hermitian ?_, ?_⟩
  · simp [conjTranspose_sum, conjTranspose_smul, Y_herm]
  · simp [conjTranspose_sum, conjTranspose_smul, Y_herm]
  · rw [psi, smul_neg, ← neg_add, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← add_smul, mul_comm Complex.I, Complex.re_add_im]
theorem sum_kron {X Y Z U T : Type} (s : Finset T) (f : T → Matrix X Y ℂ) (B : Matrix Z U ℂ) :
    (∑ t ∈ s, f t) ⊗ₖ B = ∑ t ∈ s, f t ⊗ₖ B := by
  ext p q; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
theorem cochainAction_eq_kronecker (g : GC N) : kA w g = Lam ((SymmetricComplexGL N).adp g |>.map Complex.ofRealHom) ⊗ₖ w.W g :=
  congrArg (· ⊗ₖ w.W g) (Lam_map Complex.ofRealHom ((SymmetricComplexGL N).adp g))
theorem kA_mul_sI_comm {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : kA w g * sI w = sI w * kA w g := by
  have : w.W g * w.I = w.I * w.W g := by rw [w.I_eq, (SymmetricComplexGL N).θK g hg]
  rw [signedInvolution_eq_one_kronecker, cochainAction_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, this]; simp
theorem cochainAction_mul_wedge {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : Sy.ιP N) :
    kA w g * e1 j = (∑ i, (((SymmetricComplexGL N).adp g i j : ℝ) : ℂ) • e1 i) * kA w g := by
  have := Lam_eps ((SymmetricComplexGL N).adp g |>.map Complex.ofRealHom) j
  simp only [e1, ← smul_kronecker, ← sum_kron]
  rw [cochainAction_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, this]
  simp
theorem kA_mul_kA_inv {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : kA w g * kA w g⁻¹ = 1 := by
  have a : (SymmetricComplexGL N).adp g * (SymmetricComplexGL N).adp g⁻¹ = 1 := EulerPoincareKernelHomotopy.adp_mul_adp_inv (S := SymmetricComplexGL N) hg
  have b : ((SymmetricComplexGL N).adp g).map Complex.ofRealHom * ((SymmetricComplexGL N).adp g⁻¹).map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul, a]; simp
  rw [cochainAction_eq_kronecker, cochainAction_eq_kronecker, ← mul_kronecker_mul, ← Lam_mul, b, Lam_one, ← map_mul, mul_inv_cancel, map_one]; simp
theorem vectorFieldComponent_conj {h : GC N → CochainMatrix N δ} (hk : Ker w h) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : Sy.ιP N) (x : GC N) :
    cj w h j (g⁻¹ * x * g) = ∑ i, (((SymmetricComplexGL N).adp g i j : ℝ) : ℂ) * cj w h i x := by
  have e : kA w g * (sI w * (e1 j * kA w g⁻¹)) = sI w * ∑ i, (((SymmetricComplexGL N).adp g i j : ℝ) : ℂ) • e1 i := by
    rw [← mul_assoc, kA_mul_sI_comm w hg, mul_assoc, ← mul_assoc (kA w g), cochainAction_mul_wedge w hg, mul_assoc _ (kA w g), kA_mul_kA_inv w hg, mul_one]
  have t : cj w h j (g⁻¹ * x * g) = (kA w g * (sI w * (e1 j * kA w g⁻¹)) * h x).trace := by
    have a : sI w * (e1 j * (kA w g⁻¹ * h x * kA w g)) = (sI w * (e1 j * kA w g⁻¹) * h x) * kA w g := by simp only [mul_assoc]
    rw [cj, mul_assoc g⁻¹, hk.eqL _ ((SymmetricComplexGL N).K.inv_mem hg), hk.eqR g hg, ← mul_assoc (kA w g⁻¹), a, trace_mul_comm]
    simp only [mul_assoc]
  rw [t, e]
  simp only [cj, Finset.mul_sum, Finset.sum_mul, trace_sum, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, mul_assoc]
theorem Y_conj {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (i : Sy.ιP N) :
    (g⁻¹ : GC N).val * ((SymmetricComplexGL N).Y i).1 * g.val = ∑ j, (((SymmetricComplexGL N).adp g i j : ℝ) : ℂ) • ((SymmetricComplexGL N).Y j).1 := by
  let _ : MeasurableSpace (GC N) := borel _
  have : BorelSpace (GC N) := ⟨rfl⟩
  have := EulerPoincareKernelHomotopy.conj_Y_eq_sum_adp (S := SymmetricComplexGL N) ((SymmetricComplexGL N).K.inv_mem hg) i
  rw [inv_inv, (SymmetricComplexGL N).adp_inv_eq_transpose hg] at this
  refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [transpose_apply, Complex.coe_smul]
theorem J_conj {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (y : GC N) : AntidiagonalPermGL N * ((thJ g)⁻¹ * y * g) = g⁻¹ * (AntidiagonalPermGL N * y) * g := by
  rw [thJ, (SymmetricComplexGL N).θK g hg, reversal_eq_antidiagonalPermGL_conj, _root_.mul_inv_rev, _root_.mul_inv_rev, twistElement_inv]
  simp only [← mul_assoc, twistElement_mul_self, one_mul]
theorem psi_eqv {h : GC N → CochainMatrix N δ} (hk : Ker w h) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (y : GC N) :
    psi w h ((thJ g)⁻¹ * y * g) = (g⁻¹ : GC N).val * psi w h y * g.val := by
  have e : ∀ A : Matrix (Fin N) (Fin N) ℂ, ∀ i : Sy.ιP N, ∀ c : ℂ, (g⁻¹ : GC N).val * (c • ((SymmetricComplexGL N).Y i).1) * g.val = c • ((g⁻¹ : GC N).val * ((SymmetricComplexGL N).Y i).1 * g.val) := by
    intro _ i c; simp [Matrix.mul_smul, Matrix.smul_mul]
  simp only [psi, J_conj hg, vectorFieldComponent_conj w hk hg, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, e 0, Y_conj hg, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul, mul_comm]
end ChainKernelIdentities
end TwistedTraceFormula
