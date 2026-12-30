import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.ParabolicModulus
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.ConstantTerm
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.HermitianProjection
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.TwistedDivergence
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LevelData
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
section
open Matrix MeasureTheory Filter Topology Module
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace ExponentialFlowBound
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {I : Finset ℕ}
theorem norm_exp_le_exp_norm₂ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A] [Algebra ℚ A] (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  rw [← Real.exp_eq_exp_ℝ] at h2
  refine h1.norm_le_of_bounded h2 fun n => ?_
  rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)
theorem ent_le {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) (P Q : X) : ‖A P Q‖ ≤ ‖A‖ := by
  have v1 : ‖(Pi.single Q 1 : X → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    by_cases h : i = Q <;> simp [h]
  have e : (A *ᵥ Pi.single Q 1) P = A P Q := by simp
  calc ‖A P Q‖ = ‖(A *ᵥ Pi.single Q 1) P‖ := by rw [e]
    _ ≤ ‖A *ᵥ Pi.single Q 1‖ := norm_le_pi_norm _ P
    _ ≤ ‖A‖ * ‖(Pi.single Q 1 : X → ℂ)‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖A‖ := by nlinarith [norm_nonneg A]
section ee
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (d : Fin N → ℝ)
theorem norm_expNegConstant_le_exp (s : ℝ) (P Q : CochainIndex N δ) : ‖ExpNegConstant w I d s P Q‖ ≤ Real.exp (‖c0 I d w‖ * |s|) := by
  have : Nonempty (CochainIndex N δ) := ⟨P⟩
  refine (ent_le _ P Q).trans ((norm_exp_le_exp_norm₂ _).trans (Real.exp_le_exp.2 ?_))
  rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_comm]
end ee
theorem dRl_J (hIp : ParametricIntegralSmooth) {Z0 : (SymmetricComplexGL N).g} {f : GC N → ℂ} (hf : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) {c : ℝ → ℂ} (hc : Continuous c) {α β : ℝ}
    (hab : α ≤ β) (l : List (SymmetricComplexGL N).g) :
    C.iteratedRightDeriv l (fun y => ∫ s in α..β, c s * f ((SymmetricComplexGL N).ex Z0 s * y)) =
      fun y => ∫ s in α..β, c s * C.iteratedRightDeriv l f ((SymmetricComplexGL N).ex Z0 s * y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show rightLieDerivative₂ (SymmetricComplexGL N).toLG a (C.iteratedRightDeriv l _) = _
    rw [ih]
    funext y
    exact (hIp N Z0 (C.iteratedRightDeriv l f) c α β (smooth_iteratedRightDeriv hf l) hc hab).2.2 a y
theorem bd_J (hIp : ParametricIntegralSmooth) {Z0 : (SymmetricComplexGL N).g} (hZ : inM I Z0.1) {f : GC N → ℂ} (hf : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) {c : ℝ → ℂ} (hc : Continuous c)
    {α β : ℝ} (hab : α ≤ β) {r : ℕ} {K b : ℝ} (hK : 0 ≤ K) (hcb : ∀ s ∈ Set.uIoc α β, ‖c s‖ ≤ K) (hb : C.HasBoundedLeviDerivs I r f b) :
    C.HasBoundedLeviDerivs I r (fun y => ∫ s in α..β, c s * f ((SymmetricComplexGL N).ex Z0 s * y)) (K * b * |β - α|) := fun l hl hw x hx => by
  rw [dRl_J hIp hf hc hab l]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  rw [norm_mul]
  exact mul_le_mul (hcb s hs) (hb l hl hw _ (by rw [Units.val_mul]; exact mul_mem_blockLevi (ex_M hZ s) hx)) (norm_nonneg _) hK
theorem BdM_const_mul_add (a : ℂ) {f g : GC N → ℂ} (hf : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) (hg : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG g) {r : ℕ} {b1 b2 : ℝ}
    (h1 : C.HasBoundedLeviDerivs I r f b1) (h2 : C.HasBoundedLeviDerivs I r g b2) : C.HasBoundedLeviDerivs I r (fun y => a * f y + g y) (‖a‖ * b1 + b2) := fun l hl hw x hx => by
  rw [iteratedRightDeriv_mul_add a hf hg l]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h2 l hl hw x hx))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h1 l hl hw x hx) (norm_nonneg _)
theorem BdM_linear_combination {T : Type} [Fintype T] (c : T → ℂ) {f : T → GC N → ℂ} (hf : ∀ t, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (f t)) {r : ℕ} {K b : ℝ}
    (K0 : 0 ≤ K) (hK : ∀ t, ‖c t‖ ≤ K) (h : ∀ t, C.HasBoundedLeviDerivs I r (f t) b) :
    C.HasBoundedLeviDerivs I r (fun y => ∑ t, c t * f t y) (Fintype.card T * (K * b)) := fun l hl hw x hx => by
  rw [dRl_lin c hf l]
  refine (norm_sum_le _ _).trans ?_
  have t : ∀ t ∈ (Finset.univ : Finset T), ‖c t * C.iteratedRightDeriv l (f t) x‖ ≤ K * b := fun t _ => by
    rw [norm_mul]
    exact mul_le_mul (hK t) (h t l hl hw x hx) (norm_nonneg _) K0
  simpa using Finset.sum_le_card_nsmul _ _ _ t
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas in
theorem fn_bd (I : Finset ℕ) (r : ℕ) : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (R B : ℝ) (φ : GC N → ℂ), 1 ≤ R → 0 ≤ B → IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ → HasCompactSupport φ →
    (∀ y, φ y ≠ 0 → memExpEntryBall R y) → (∀ l : List (Sy.ιP N ⊕ Sy.ιK N), l.length ≤ r → ∀ x, ‖dRw l φ x‖ ≤ B) →
    C.HasBoundedLeviDerivs I r (cT I φ) (Cc * Real.exp (Cc * R) * B) := by
  obtain ⟨C0, h0, hc⟩ := exists_ch_ex_eq_exp (N := N) I
  obtain ⟨κ, hκ, hco⟩ := coef (N := N)
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℝ (Pn N I → ℂ) := ⟨_, rfl⟩
  obtain ⟨v1, hv⟩ : ∃ v1, v1 = (volume : Measure (Pn N I → ℂ)).real (Metric.closedBall 0 1) := ⟨_, rfl⟩
  have v0 : 0 ≤ v1 := hv ▸ measureReal_nonneg
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 1 := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; exact zero_le_one
  obtain ⟨ck, hck⟩ : ∃ ck : ℝ, ck = Fintype.card (Sy.ιP N ⊕ Sy.ιK N) * κ := ⟨_, rfl⟩
  have ck0 : 0 ≤ ck := by rw [hck]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + ck) ^ r := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 + C0) ^ r := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = Q * P * C1 * (N : ℝ) ^ d * v1 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have dd0 : (0 : ℝ) ≤ d := by positivity
  refine ⟨1 + 2 * d + A, by positivity, fun R B φ hR B0 hs hcs hsup hB l hl hU x hx => ?_⟩
  have word : ∀ l : List (SymmetricComplexGL N).g, l.length ≤ r → (∀ Z ∈ l, ∀ a b, ‖Z.1 a b‖ ≤ 1) → ∀ x, ‖C.iteratedRightDeriv l φ x‖ ≤ P * (C1 * B) := fun l hl hu x => by
    have := bd_word hκ hco l.length l rfl hu _ hs (C1 * B) (fun v hv x => by
      rw [hC1, one_mul]
      exact hB v (hv.trans hl) x) x
    rw [← hck] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hP]
    exact (pow_le_pow_left₀ ck0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hl)
  have b1 := bd_T h0 hc l.length l rfl hU _ hs hcs hsup (P * (C1 * B))
    (fun l' hl' hU' x => word l' (hl'.trans hl) (fun Z hZ => (hU' Z hZ).2) x) x hx
  refine b1.trans ?_
  have e1 : (1 + C0) ^ l.length ≤ Q := hQ ▸ pow_le_pow_right₀ (by linarith) hl
  rw [vol_eq I (by positivity), ← hd, ← hv]
  have e2 : ((N : ℝ) * (Real.exp R * Real.exp R)) ^ d = (N : ℝ) ^ d * Real.exp (2 * d * R) := by
    rw [mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2; ring
  rw [e2]
  exact fin_le e1 hA hR dd0 A0 B0 v0 (by positivity) P0 C10
end ExponentialFlowBound
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix MeasureTheory Filter Topology Module
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace ExponentialFlowBound
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
theorem sum_sum_sum_eq_sum_prod {X : Type} [Fintype X] (g : X → X → X → ℂ) :
    ∑ P, ∑ Q, ∑ R, g P Q R = ∑ t : X × X × X, g t.1 t.2.1 t.2.2 := by
  simp only [Fintype.sum_prod_type]
theorem tr_eq {d : Fin N → ℝ} {F : GC N → CochainMatrix N δ} (hF : SmoothMatrixEntries F) (D : CochainMatrix N δ) (α β : ℝ) :
    (fun y => (D * KernelIntervalIntegral w I d F α β y).trace) = fun y => ∑ t : CochainIndex N δ × CochainIndex N δ × CochainIndex N δ, D t.1 t.2.1 *
      ∫ s in α..β, ExpNegConstant w I d s t.2.1 t.2.2 * (fun x => F x t.2.2 t.1) ((SymmetricComplexGL N).ex (xg d) s * y) := by
  funext y
  simp only [trace, diag, mul_apply, Ak_apply_eq_sum_integral w I d hF, Finset.mul_sum]
  exact sum_sum_sum_eq_sum_prod (fun P Q R => D P Q * ∫ s in α..β, ExpNegConstant w I d s Q R * F ((SymmetricComplexGL N).ex (xg d) s * y) R P)
theorem trace_mul_kernelL1Norm_bound {d : Fin N → ℝ} (hd : ∀ a b, bk I a = bk I b → d a = d b) {F : GC N → CochainMatrix N δ} (hF : SmoothMatrixEntries F) (hIp : ParametricIntegralSmooth) {α β : ℝ}
    (hab : α ≤ β) {r : ℕ} {K b Lg Dm : ℝ} (K0 : 0 ≤ K) (hE : ∀ s ∈ Set.uIoc α β, ∀ Q R, ‖ExpNegConstant w I d s Q R‖ ≤ K)
    (hFb : ∀ P Q, C.HasBoundedLeviDerivs I r (fun y => F y P Q) b) (hl : |β - α| = Lg) (D : CochainMatrix N δ) (D0 : 0 ≤ Dm) (hD : ∀ P Q, ‖D P Q‖ ≤ Dm) :
    C.HasBoundedLeviDerivs I r (fun y => (D * KernelIntervalIntegral w I d F α β y).trace) ((Fintype.card (CochainIndex N δ × CochainIndex N δ × CochainIndex N δ) : ℝ) * (Dm * (K * b * Lg))) := by
  rw [tr_eq w hF D α β, ← hl]
  exact BdM_linear_combination (fun t : CochainIndex N δ × CochainIndex N δ × CochainIndex N δ => D t.1 t.2.1)
    (f := fun t y => ∫ s in α..β, ExpNegConstant w I d s t.2.1 t.2.2 * (fun x => F x t.2.2 t.1) ((SymmetricComplexGL N).ex (xg d) s * y))
    (fun t => (hIp N (xg d) _ _ α β (hF _ _) (cE w I d hF _ _) hab).1) D0 (fun t => hD _ _)
    (fun t => bd_J hIp (xi_M I d hd) (hF _ _) (cE w I d hF _ _) hab K0 (fun s hs => hE s hs _ _) (hFb _ _))
theorem phi_eq (k : GC N → CochainMatrix N δ) (S : ℝ) (tt : GC N → ℝ) (V : Mx N) (y : GC N) : phi w (AuxHomotopyOperator w I k S tt) V y =
    (-1) * ((TwistedTraceOperator w * ev δ V * io (dI I : Fin N → ℝ) δ) * KernelIntervalIntegral w I (dI I) (Fn I k) (-S) 0 y).trace +
      uC tt y * (1 * ((TwistedTraceOperator w * ev δ V * io (dI I : Fin N → ℝ) δ) * KernelIntervalIntegral w I (dI I) (Fn I k) 0 S y).trace +
        ((TwistedTraceOperator w * ev δ V * io (dI I : Fin N → ℝ) δ) * KernelIntervalIntegral w I (dI I) (Fn I k) (-S) 0 y).trace) := by
  simp only [phi, AuxHomotopyOperator, eta]
  rw [← mul_assoc (TwistedTraceOperator w * ev δ V), mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring
theorem psi_eq (B : GC N → CochainMatrix N δ) (Pr : Mx N →ₗ[ℝ] Mx N) (T : Mx N) (y : GC N) :
    (T * projectedVectorField w B Pr y).trace = ∑ j, (-(T * Pr (rv (HermitianBasisMatrix₂ j))).trace) * phi w B (HermitianBasisMatrix₂ j) y := by
  simp only [projectedVectorField, Matrix.mul_neg, Finset.mul_sum, mul_smul_comm, trace_neg, trace_sum, trace_smul, smul_eq_mul, neg_mul,
    Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => mul_comm _ _)
theorem tr_T {T M : Mx N} (hT : ∀ a b, ‖T a b‖ ≤ 1) : ‖(T * M).trace‖ ≤ ∑ a, ∑ b, ‖M b a‖ := by
  simp only [trace, diag, mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hT a b)
theorem psi_bd (hMul : BdMul) (hIp : ParametricIntegralSmooth) {k : GC N → CochainMatrix N δ} (hk : Ker w k) {tt : GC N → ℝ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt) {r : ℕ}
    {S K b Cb Dm τ W : ℝ} (S0 : 0 ≤ S) (K0 : 0 ≤ K) (b0 : 0 ≤ b) (Cb0 : 0 ≤ Cb) (D0 : 0 ≤ Dm) (τ0 : 0 ≤ τ)
    (hW : W = (Fintype.card (CochainIndex N δ × CochainIndex N δ × CochainIndex N δ) : ℝ) * (Dm * (K * b * S)))
    (hE : ∀ s, |s| ≤ S → ∀ Q R, ‖ExpNegConstant w I (dI I) s Q R‖ ≤ K) (hu : C.HasBoundedLeviDerivs I r (uC tt) Cb)
    (hF : ∀ P Q, C.HasBoundedLeviDerivs I r (fun y => Fn I k y P Q) b)
    (hD : ∀ (j : ιP N) P Q, ‖(TwistedTraceOperator w * ev δ (HermitianBasisMatrix₂ j) * io (dI I : Fin N → ℝ) δ) P Q‖ ≤ Dm)
    (Pr : Mx N →ₗ[ℝ] Mx N) (T : Mx N) (hT : ∀ j : ιP N, ‖(T * Pr (rv (HermitianBasisMatrix₂ j))).trace‖ ≤ τ) :
    C.HasBoundedLeviDerivs I r (fun y => (T * projectedVectorField w (AuxHomotopyOperator w I k S tt) Pr y).trace)
      ((Fintype.card (ιP N) : ℝ) * (τ * (‖(-1 : ℂ)‖ * W + 2 ^ r * (Cb * (‖(1 : ℂ)‖ * W + W))))) := by
  have hFs : SmoothMatrixEntries (Fn I k) := smoothMatrixEntries_Fn w hk
  have sA1 : SmoothMatrixEntries (KernelIntervalIntegral w I (dI I) (Fn I k) 0 S) := smoothMatrixEntries_Ak w I (dI I) hFs hIp S0
  have sA2 : SmoothMatrixEntries (KernelIntervalIntegral w I (dI I) (Fn I k) (-S) 0) := smoothMatrixEntries_Ak w I (dI I) hFs hIp (by linarith)
  have su := Sm_uC hs
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have key : ∀ j : ιP N, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (phi w (AuxHomotopyOperator w I k S tt) (HermitianBasisMatrix₂ j)) ∧ C.HasBoundedLeviDerivs I r (phi w (AuxHomotopyOperator w I k S tt) (HermitianBasisMatrix₂ j))
      (‖(-1 : ℂ)‖ * W + 2 ^ r * (Cb * (‖(1 : ℂ)‖ * W + W))) := fun j => by
    have e := funext (phi_eq w (I := I) k S tt (HermitianBasisMatrix₂ j))
    rw [e]
    set D : CochainMatrix N δ := TwistedTraceOperator w * ev δ (HermitianBasisMatrix₂ j) * io (dI I : Fin N → ℝ) δ with hDd
    have sG1 := smooth_trace_const_mul sA1 D
    have sG2 := smooth_trace_const_mul sA2 D
    have sM : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => 1 * (D * KernelIntervalIntegral w I (dI I) (Fn I k) 0 S y).trace + (D * KernelIntervalIntegral w I (dI I) (Fn I k) (-S) 0 y).trace :=
      ((smooth_const_lieGroup 1).mul sG1).add sG2
    have sU := su.mul sM
    have b1 : C.HasBoundedLeviDerivs I r (fun y => (D * KernelIntervalIntegral w I (dI I) (Fn I k) 0 S y).trace) W := by
      rw [hW]
      exact trace_mul_kernelL1Norm_bound w dI_eq_of_bk_eq hFs hIp S0 K0 (fun s hs Q R => hE s (by
        rw [Set.uIoc_of_le S0] at hs
        exact abs_le.2 ⟨by linarith [hs.1], hs.2⟩) Q R) hF (by simp [abs_of_nonneg S0]) D D0 (hD j)
    have b2 : C.HasBoundedLeviDerivs I r (fun y => (D * KernelIntervalIntegral w I (dI I) (Fn I k) (-S) 0 y).trace) W := by
      rw [hW]
      exact trace_mul_kernelL1Norm_bound w dI_eq_of_bk_eq hFs hIp (by linarith) K0 (fun s hs Q R => hE s (by
        rw [Set.uIoc_of_le (by linarith)] at hs
        exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) Q R) hF (by simp [abs_of_nonneg S0]) D D0 (hD j)
    have bM := BdM_const_mul_add 1 sG1 sG2 b1 b2
    have bU := hMul N I r (uC tt) _ Cb _ su sM Cb0 (by positivity) hu bM
    exact ⟨((smooth_const_lieGroup (-1)).mul sG2).add sU, BdM_const_mul_add (-1) sG2 sU b2 bU⟩
  rw [funext (psi_eq w (AuxHomotopyOperator w I k S tt) Pr T)]
  exact BdM_linear_combination _ (fun j => (key j).1) τ0 (fun j => by rw [norm_neg]; exact hT j) (fun j => (key j).2)
theorem fin2 {E0 c CF Ct R B : ℝ} (hE : 0 ≤ E0) (hc : 0 ≤ c) (hF : 0 ≤ CF) (hCt : 0 ≤ Ct) (hR : 1 ≤ R) (hB : 0 ≤ B) :
    E0 * (Real.exp (c * (Ct * R + 1)) * (CF * Real.exp (CF * R) * B) * (Ct * R + 1)) ≤
      (E0 * Real.exp (c + 1) * CF + ((c + 1) * Ct + CF)) * Real.exp ((E0 * Real.exp (c + 1) * CF + ((c + 1) * Ct + CF)) * R) * B := by
  set S := Ct * R + 1 with hS
  have S0 : 0 ≤ S := by positivity
  have s1 : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  have A0 : 0 ≤ E0 * Real.exp (c + 1) * CF := by positivity
  have G0 : 0 ≤ (c + 1) * Ct + CF := by positivity
  have e1 : Real.exp (c * S) * S ≤ Real.exp (c + 1) * Real.exp ((c + 1) * Ct * R) := by
    calc _ ≤ Real.exp (c * S) * Real.exp S := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hS]; ring
  calc _ = E0 * CF * B * Real.exp (CF * R) * (Real.exp (c * S) * S) := by ring
    _ ≤ E0 * CF * B * Real.exp (CF * R) * (Real.exp (c + 1) * Real.exp ((c + 1) * Ct * R)) := by gcongr
    _ = (E0 * Real.exp (c + 1) * CF) * Real.exp (((c + 1) * Ct + CF) * R) * B := by
      have : ((c + 1) * Ct + CF) * R = (c + 1) * Ct * R + CF * R := by ring
      rw [this, Real.exp_add ((c + 1) * Ct * R) (CF * R)]; ring
    _ ≤ _ := by
      have l1 : ((c + 1) * Ct + CF) * R ≤ (E0 * Real.exp (c + 1) * CF + ((c + 1) * Ct + CF)) * R :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have l2 := Real.exp_le_exp.2 l1
      have l3 : E0 * Real.exp (c + 1) * CF ≤ E0 * Real.exp (c + 1) * CF + ((c + 1) * Ct + CF) := by linarith
      gcongr
end ExponentialFlowBound
open ExponentialFlowBound UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm in
theorem bdP : TwistedConstantTermBound := by
  intro hMul hStep hIp N δ _ _ w I hI r Ct L Pr hCt
  obtain ⟨CF, F0, hCF⟩ := fn_bd (N := N) I r
  obtain ⟨Cb, Cb0, hCb⟩ := hStep N I r L
  obtain ⟨Dm0, hDm0⟩ := Finite.exists_le (fun t : ιP N × CochainIndex N δ × CochainIndex N δ =>
    ‖(TwistedTraceOperator w * ev δ (HermitianBasisMatrix₂ t.1) * io (dI I : Fin N → ℝ) δ) t.2.1 t.2.2‖)
  obtain ⟨τ0, hτ0⟩ := Finite.exists_le (fun j : ιP N => ∑ a, ∑ b, ‖Pr (rv (HermitianBasisMatrix₂ j)) b a‖)
  obtain ⟨c, hc⟩ : ∃ c, c = ‖c0 I (dI I : Fin N → ℝ) w‖ := ⟨_, rfl⟩
  have c0' : 0 ≤ c := hc ▸ norm_nonneg _
  obtain ⟨n3, hn3⟩ : ∃ n3 : ℝ, n3 = (Fintype.card (CochainIndex N δ × CochainIndex N δ × CochainIndex N δ) : ℝ) := ⟨_, rfl⟩
  have n30 : 0 ≤ n3 := by rw [hn3]; positivity
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = (Fintype.card (ιP N) : ℝ) * (|τ0| * (n3 * |Dm0| * (1 + 2 ^ r * (Cb * 2)))) := ⟨_, rfl⟩
  have E00 : 0 ≤ E0 := by rw [hE0]; positivity
  refine ⟨E0 * Real.exp (c + 1) * CF + ((c + 1) * Ct + CF), by positivity, fun R B k tt hR hk hb hB hs had hder T hT => ?_⟩
  have B0 : 0 ≤ B := (ChainKernelIdentities.kernelDerivativeSupNorm_nonneg r k).trans hB
  have S0 : 0 ≤ Ct * R + 1 := by positivity
  have hFb : ∀ P Q, C.HasBoundedLeviDerivs I r (fun y => Fn I k y P Q) (CF * Real.exp (CF * R) * B) := fun P Q =>
    hCF R B (fun x => k x P Q) hR B0 (ChainKernelIdentities.smE hk.1.sm P Q) (hk.1.cs.comp_left (g := fun m : CochainMatrix N δ => m P Q) rfl)
      (fun y hy => hb y fun h0 => hy (by simp [h0]))
      (fun l hl x => (ChainKernelIdentities.norm_wordRightDeriv_le_derivativeSupNorm (ChainKernelIdentities.smE hk.1.sm P Q) (hk.1.cs.comp_left (g := fun m : CochainMatrix N δ => m P Q) rfl) hl x).trans
        ((ChainKernelIdentities.derivativeSupNorm_entry_le r k P Q).trans hB))
  have main := psi_bd w hMul hIp hk.1 hs (r := r) (S := Ct * R + 1) (K := Real.exp (c * (Ct * R + 1)))
    (b := CF * Real.exp (CF * R) * B) (Cb := Cb) (Dm := |Dm0|) (τ := |τ0|) (W := _) S0 (Real.exp_pos _).le (by positivity) Cb0
    (abs_nonneg _) (abs_nonneg _) rfl
    (fun s hs Q R' => (norm_expNegConstant_le_exp w (dI I) s Q R').trans (Real.exp_le_exp.2 (by
      rw [← hc]; exact mul_le_mul_of_nonneg_left hs c0')))
    (hCb tt hs had hder) hFb (fun j P Q => (hDm0 (j, P, Q)).trans (le_abs_self _)) Pr T
    (fun j => (tr_T hT).trans ((hτ0 j).trans (le_abs_self _)))
  refine fun l hl hw x hx => (main l hl hw x hx).trans (le_trans (le_of_eq ?_) (fin2 E00 c0' F0 hCt hR B0))
  rw [hE0, ← hn3, norm_neg, norm_one]
  ring
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace LeviKernelConjugation
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}

def BlockMask (I : Finset ℕ) (c : ℕ → ℕ → ℂ) (Y : Mx N) : Mx N := of fun a b => c (bk I a) (bk I b) * Y a b
theorem Mk_conj (c : ℕ → ℕ → ℂ) {g h : Mx N} (hg : inM I g) (hh : inM I h) (Y : Mx N) :
    BlockMask I c (g * Y * h) = g * BlockMask I c Y * h := by
  ext a b
  simp only [BlockMask, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : bk I a = bk I x
  · by_cases h2 : bk I e = bk I b
    · rw [h1, ← h2]; ring
    · rw [hh e b h2]; simp
  · rw [hg a x h1]; simp
theorem Xo_eq_Mk_sign (Y : Mx N) : CompactPart I Y = BlockMask I (fun u v => (if v < u then 1 else 0) - (if u < v then 1 else 0)) Y := by
  ext a b
  simp only [CompactPart, strictBlockLowerPart, mU, BlockMask, of_apply, Matrix.sub_apply]
  split_ifs <;> simp
theorem Xo_Cg_comm {g : GC N} (hm : inM I g.val) (V : Mx N) : CompactPart I (GroupConjMatrix g V) = GroupConjMatrix g (CompactPart I V) := by
  simp only [GroupConjMatrix, Xo_eq_Mk_sign]
  exact Mk_conj _ hm (inv_mem_blockLevi hm) V
def fF (I : Finset ℕ) : Mx N →ₗ[ℝ] Mx N →ₗ[ℝ] CochainMatrix N δ :=
  LinearMap.mk₂ ℝ (fun Y V => ev δ Y * CompactActionDerivExtended w (CompactPart I V))
    (fun A B V => by rw [show ev δ (A + B) = ev δ A + ev δ B from map_add (evL δ) A B, add_mul])
    (fun c A V => by rw [show ev δ (c • A) = c • ev δ A from map_smul (evL δ) c A, smul_mul_assoc])
    (fun Y A B => by rw [Xo_map_add, show CompactActionDerivExtended w (CompactPart I A + CompactPart I B) = CompactActionDerivExtended w (CompactPart I A) + CompactActionDerivExtended w (CompactPart I B) from map_add (DqL w) _ _, mul_add])
    (fun c Y A => by
      rw [show CompactPart I (c • A) = c • CompactPart I A from map_smul (XoL I) c A, show CompactActionDerivExtended w (c • CompactPart I A) = c • CompactActionDerivExtended w (CompactPart I A) from map_smul (DqL w) c _,
        mul_smul_comm])
theorem kA_commute_sum_e1_mul_Dx {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hm : inM I g.val) :
    kA w g * (∑ i, e1 i * CompactDerivAlongBasis I w i) = (∑ i, e1 i * CompactDerivAlongBasis I w i) * kA w g := by
  have h : ∀ i, kA w g * (e1 i * CompactDerivAlongBasis I w i) = fF w I (GroupConjMatrix g (HermitianBasisMatrix₂ i)) (GroupConjMatrix g (HermitianBasisMatrix₂ i)) * kA w g := fun i => by
    have a := kA_mul_ev w hg (hermitian_conjTranspose_Yv i)
    rw [ev_Y] at a
    rw [← mul_assoc, a, mul_assoc, Dx_eq_Dq_Xo, kA_mul_Dq w hg (Xo_skewHermitian I (hermitian_conjTranspose_Yv i)), ← mul_assoc, ← Xo_Cg_comm hm]; rfl
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_mul, casimir_sum_groupConjMatrix_invariant (fF w I) hg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show ev δ (HermitianBasisMatrix₂ i) * CompactActionDerivExtended w (CompactPart I (HermitianBasisMatrix₂ i)) = _
  rw [ev_Y, Dx_eq_Dq_Xo]
theorem kA_commute_CL {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hm : inM I g.val) : kA w g * LeftZeroOrderTerm I w = LeftZeroOrderTerm I w * kA w g := by
  have e : LeftZeroOrderTerm I w = -(∑ i, e1 i * CompactDerivAlongBasis I w i) + WedgeCoefficientSum w := by
    simp only [LeftZeroOrderTerm, WedgeCoefficientSum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [e, mul_add, add_mul, mul_neg, neg_mul, kA_commute_sum_e1_mul_Dx w hg hm, kA_mul_Ew_comm w hg]
def cfL (i : ιP N) : Mx N →ₗ[ℝ] ℝ where
  toFun V := cf V i
  map_add' A B := realTraceInner_add_right _ _ _
  map_smul' c A := realTraceInner_smul_right _ _ _
theorem cf_Yv (i j : ιP N) : cf (HermitianBasisMatrix₂ j) i = if i = j then 1 else 0 := ip_Yv_Yv_orthonormal i j
theorem sum_cf_mul_adp_of_fixed {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) {x : Mx N} (hx : xᴴ = x) (hc : GroupConjMatrix g⁻¹ x = x) (i : ιP N) :
    ∑ j, cf x j * (SymmetricComplexGL N).adp g j i = cf x i := by
  have hi := (SymmetricComplexGL N).K.inv_mem hg
  have e2 : x = ∑ j, cf x j • HermitianBasisMatrix₂ j := (sum_ip_smul_Yv_of_hermitian hx).symm
  have e3 : GroupConjMatrix g⁻¹ x = ∑ j, cf x j • GroupConjMatrix g⁻¹ (HermitianBasisMatrix₂ j) := by
    conv_lhs => rw [e2]
    have e := map_sum (CgL g⁻¹) (fun j => cf x j • HermitianBasisMatrix₂ j) Finset.univ
    simp only [map_smul] at e
    exact e
  have e4 : ∀ j, cf (GroupConjMatrix g⁻¹ (HermitianBasisMatrix₂ j)) i = (SymmetricComplexGL N).adp g j i := fun j => by
    have e := map_sum (cfL i) (fun l => (SymmetricComplexGL N).adp g⁻¹ l j • HermitianBasisMatrix₂ l) Finset.univ
    simp only [map_smul] at e
    rw [Cg_Y hi, show cf (∑ l, (SymmetricComplexGL N).adp g⁻¹ l j • HermitianBasisMatrix₂ l) i = cfL i (∑ l, (SymmetricComplexGL N).adp g⁻¹ l j • HermitianBasisMatrix₂ l) from rfl, e]
    have y : ∀ x, cfL i (HermitianBasisMatrix₂ x) = if i = x then 1 else 0 := fun x => cf_Yv i x
    simp [y, (SymmetricComplexGL N).adp_inv_eq_transpose hg]
  have e5 := map_sum (cfL i) (fun j => cf x j • GroupConjMatrix g⁻¹ (HermitianBasisMatrix₂ j)) Finset.univ
  simp only [map_smul] at e5
  have e6 : cf x i = cfL i (GroupConjMatrix g⁻¹ x) := by rw [hc]; rfl
  rw [e6, e3, e5]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  exact congrArg _ (e4 j).symm
variable (I) (d : Fin N → ℝ)
theorem Lam_ih (hd : ∀ a b, bk I a = bk I b → d a = d b) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hm : inM I g.val) :
    Lam (((SymmetricComplexGL N).adp g).map Complex.ofRealHom) * ih d = ih d * Lam (((SymmetricComplexGL N).adp g).map Complex.ofRealHom) := by
  set a := (SymmetricComplexGL N).adp g with ha
  set L := Lam (a.map Complex.ofRealHom) with hL
  have T : ∀ j, (eps ℂ j)ᵀ * L = L * ∑ i, ((a j i : ℝ) : ℂ) • (eps ℂ i)ᵀ := fun j => by
    have h := congrArg transpose (Lam_eps ((a.map Complex.ofRealHom)ᵀ) j)
    rw [Lam_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_sum] at h
    simpa [transpose_smul] using h
  have hx : GroupConjMatrix g⁻¹ (xiM d) = xiM d := by
    have := xi_comm I d hd (inv_mem_blockLevi hm)
    simp only [GroupConjMatrix, inv_inv]
    rw [← this, Matrix.mul_assoc, ← Units.val_mul]; simp
  have C := sum_cf_mul_adp_of_fixed hg (xiM_conjTranspose d) hx
  have e : ih d * L = L * ∑ j, (cf (xiM d) j : ℂ) • ∑ i, ((a j i : ℝ) : ℂ) • (eps ℂ i)ᵀ := by
    simp only [ih, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, T, mul_smul_comm]
  rw [e]
  congr 1
  simp only [ih, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have := congrArg (fun r : ℝ => (r : ℂ)) (C i)
  simpa using this.symm
theorem kA_comm_io (hd : ∀ a b, bk I a = bk I b → d a = d b) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hm : inM I g.val) :
    kA w g * io d δ = io d δ * kA w g := by
  rw [ChainKernelIdentities.cochainAction_eq_kronecker, io, ← mul_kronecker_mul, ← mul_kronecker_mul, Lam_ih I d hd hg hm, mul_one, one_mul]
theorem c0_commute_kA (hd : ∀ a b, bk I a = bk I b → d a = d b) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hm : inM I g.val) :
    c0 I d w * kA w g = kA w g * c0 I d w := by
  rw [← CL_anticommutator_io, add_mul, mul_add, mul_assoc, mul_assoc, ← kA_comm_io w I d hd hg hm, ← kA_commute_CL w hg hm,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, kA_commute_CL w hg hm, kA_comm_io w I d hd hg hm]
end LeviKernelConjugation
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
namespace LeviKernelConjugation
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}

variable (I) (d : Fin N → ℝ)
theorem Fn_eq {k : GC N → CochainMatrix N δ} (hk : Ker w k) {a b : GC N} (ha : a ∈ (SymmetricComplexGL N).K) (hb : b ∈ (SymmetricComplexGL N).K) (hm : inM I b.val) (y : GC N) :
    Fn I k (a * y * b) = kA w a * Fn I k y * kA w b := by
  have c := k_Cc w hk
  have e : Fn I k (a * y * b) = Fn I (fun x => kA w a * k x * kA w b) y := by
    ext P Q
    simp only [Fn, of_apply, constantTerm_eq_integral]
    refine (T_sh hm (fun x => k x P Q) (a * y)).trans ?_
    rw [ch_eq_one_of_mem_K I hb hm, inv_one, one_smul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    show k (a * y * nG I u * b) P Q = (kA w a * k (y * nG I u) * kA w b) P Q
    rw [mul_assoc a y, hk.eqR b hb, hk.eqL a ha]
  rw [e, Fn_mulR (c.mulL _), Fn_mulL c]
theorem kap_eq (hd : ∀ a b, bk I a = bk I b → d a = d b) {F : GC N → CochainMatrix N δ} {a b : GC N} (ham : inM I a.val)
    (hF : ∀ y, F (a * y * b) = kA w a * F y * kA w b) (hc : c0 I d w * kA w a = kA w a * c0 I d w) (s : ℝ) (y : GC N) :
    kap w I d F s (a * y * b) = kA w a * kap w I d F s y * kA w b := by
  have e : aa d s * (a * y * b) = a * (aa d s * y) * b := by
    rw [← mul_assoc, ← mul_assoc, aa_comm_of_inM I d hd s ham, mul_assoc a (aa d s) y]
  simp only [kap]
  rw [e, hF, ← mul_assoc, ← mul_assoc, EE_commute_of_c0_commute w I d hc s]
  simp only [mul_assoc]
theorem Ak_mul_mul_equivariant (hd : ∀ a b, bk I a = bk I b → d a = d b) {F : GC N → CochainMatrix N δ} (hs : SmoothMatrixEntries F) {a b : GC N} (ham : inM I a.val)
    (hF : ∀ y, F (a * y * b) = kA w a * F y * kA w b) (hc : c0 I d w * kA w a = kA w a * c0 I d w) (α β : ℝ) (y : GC N) :
    KernelIntervalIntegral w I d F α β (a * y * b) = kA w a * KernelIntervalIntegral w I d F α β y * kA w b := by
  have c := Cts_kap_apply w I d hs y
  simp only [KernelIntervalIntegral]
  rw [show (fun s => kap w I d F s (a * y * b)) = fun s => kA w a * kap w I d F s y * kA w b from
    funext fun s => kap_eq w I d hd ham hF hc s y, II_mul_const (c.mulL (kA w a)) (kA w b), II_const_mul c (kA w a)]
theorem Bf_mul_mul {k : GC N → CochainMatrix N δ} (hk : Ker w k) {tt : GC N → ℝ} (S : ℝ) {a b : GC N} (ha : a ∈ (SymmetricComplexGL N).K) (hb : b ∈ (SymmetricComplexGL N).K)
    (ham : inM I a.val) (hbm : inM I b.val) {y : GC N} (hu : tt (a * y * b) = tt y) :
    AuxHomotopyOperator w I k S tt (a * y * b) = kA w a * AuxHomotopyOperator w I k S tt y * kA w b := by
  have hF := Fn_eq w I hk ha hb hbm
  have hc := c0_commute_kA w I (dI I) dI_eq_of_bk_eq ha ham
  have hi := kA_comm_io w I (dI I) dI_eq_of_bk_eq ha ham
  have hA := Ak_mul_mul_equivariant w I (dI I) dI_eq_of_bk_eq (smoothMatrixEntries_Fn w hk) ham hF hc
  simp only [AuxHomotopyOperator, eta, uC, hu, hA]
  generalize ((Real.smoothTransition (tt y) : ℝ) : ℂ) = u
  generalize KernelIntervalIntegral w I (dI I) (Fn I k) 0 S y = X
  generalize KernelIntervalIntegral w I (dI I) (Fn I k) (-S) 0 y = X'
  have e : u • (kA w a * X * kA w b) + (u - 1) • (kA w a * X' * kA w b) = kA w a * (u • X + (u - 1) • X') * kA w b := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [e, ← mul_assoc, ← mul_assoc, ← hi]
  simp only [mul_assoc]
theorem Cg_mul (a b : GC N) (V : Mx N) : GroupConjMatrix (a * b) V = GroupConjMatrix a (GroupConjMatrix b V) := by
  simp only [GroupConjMatrix, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
theorem Cg_one (V : Mx N) : GroupConjMatrix (1 : GC N) V = V := by simp [GroupConjMatrix]
theorem Cg_cancel (a : GC N) (V : Mx N) : GroupConjMatrix a⁻¹ (GroupConjMatrix a V) = V := by
  rw [← Cg_mul, inv_mul_cancel, Cg_one]
theorem th_eq {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : (thJ g)⁻¹ = (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ := by
  rw [thJ, (SymmetricComplexGL N).θK g hg, ChainKernelIdentities.reversal_eq_antidiagonalPermGL_conj]
theorem h_K {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : AntidiagonalPermGL N * g * AntidiagonalPermGL N ∈ (SymmetricComplexGL N).K := (SymmetricComplexGL N).K.mul_mem ((SymmetricComplexGL N).K.mul_mem twistElement_mem_maximalCompact hg) twistElement_mem_maximalCompact
theorem h_M (hI : IsThetaStableBreakSet N I) {g : GC N} (hm : inM I g.val) : inM I (AntidiagonalPermGL N * g * AntidiagonalPermGL N).val := fun a b hne => by
  have e : (AntidiagonalPermGL N * g * AntidiagonalPermGL N).val = GroupConjMatrix (AntidiagonalPermGL N) g.val := by
    rw [GroupConjMatrix, ChainKernelIdentities.twistElement_inv]; rfl
  rw [e, Cg_J_ap]
  refine hm _ _ ?_
  rw [blockIndex_rev hI, blockIndex_rev hI]
  have := bk_le_card₂ I a
  have := bk_le_card₂ I b
  omega
theorem J_mul_conj_inv (g : GC N) : AntidiagonalPermGL N * (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ = g⁻¹ * AntidiagonalPermGL N := by
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ChainKernelIdentities.twistElement_inv]
  simp only [← mul_assoc, ChainKernelIdentities.twistElement_mul_self, one_mul]
theorem trace_IJ_ev_kA_conj {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) {V : Mx N} (hV : Vᴴ = V) (X : CochainMatrix N δ) :
    (TwistedTraceOperator w * ev δ V * (kA w (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ * X * kA w g)).trace = (TwistedTraceOperator w * ev δ (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) V) * X).trace := by
  have hK := h_K hg
  have hJ : kA w g * TwistedTraceOperator w = TwistedTraceOperator w * kA w (AntidiagonalPermGL N * g * AntidiagonalPermGL N) := by
    rw [TwistedTraceOperator, ← mul_assoc, ChainKernelIdentities.kA_mul_sI_comm w hg, mul_assoc, mul_assoc, ← kA_mul_of_mem_K w hg twistElement_mem_maximalCompact, ← kA_mul_of_mem_K w twistElement_mem_maximalCompact hK]
    congr 2
    simp only [← mul_assoc, ChainKernelIdentities.twistElement_mul_self, one_mul]
  have key : kA w g * (TwistedTraceOperator w * ev δ V * kA w (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹) = TwistedTraceOperator w * ev δ (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) V) := by
    rw [← mul_assoc, ← mul_assoc, hJ, mul_assoc (TwistedTraceOperator w) (kA w (AntidiagonalPermGL N * g * AntidiagonalPermGL N)), kA_mul_ev w hK hV, ← mul_assoc, mul_assoc _ (kA w (AntidiagonalPermGL N * g * AntidiagonalPermGL N)),
      ChainKernelIdentities.kA_mul_kA_inv w hK, mul_one]
  have a : TwistedTraceOperator w * ev δ V * (kA w (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ * X * kA w g) = (TwistedTraceOperator w * ev δ V * kA w (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ * X) * kA w g := by
    simp only [mul_assoc]
  rw [a, trace_mul_comm, ← mul_assoc, key]
theorem phi_add (B : GC N → CochainMatrix N δ) (A A' : Mx N) (y : GC N) : phi w B (A + A') y = phi w B A y + phi w B A' y := by
  simp only [phi]
  rw [show ev δ (A + A') = ev δ A + ev δ A' from map_add (evL δ) A A', mul_add, add_mul, trace_add]
theorem phi_smul (B : GC N → CochainMatrix N δ) (c : ℝ) (A : Mx N) (y : GC N) : phi w B (c • A) y = (c : ℂ) * phi w B A y := by
  simp only [phi]
  rw [show ev δ (c • A) = c • ev δ A from map_smul (evL δ) c A, mul_smul_comm, smul_mul_assoc, trace_smul, Complex.real_smul]
def fQ (B : GC N → CochainMatrix N δ) (p : Mx N →ₗ[ℝ] Mx N) (y : GC N) : Mx N →ₗ[ℝ] Mx N →ₗ[ℝ] Mx N :=
  LinearMap.mk₂ ℝ (fun Y V => phi w B Y y • p V)
    (fun A A' V => by rw [phi_add, add_smul])
    (fun c A V => by rw [phi_smul, mul_smul, Complex.coe_smul])
    (fun Y A A' => by rw [map_add, smul_add])
    (fun c Y A => by rw [map_smul, smul_comm])
end LeviKernelConjugation
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm LeviKernelConjugation
theorem eqvP : EqvP := by
  intro N δ _ _ w I hI k tt S Pr hk hIp hS hadd htt hPr g hg hm y hy
  have hK := h_K hg
  have hM := h_M I hI hm
  have hK' := (SymmetricComplexGL N).K.inv_mem hK
  have hM' := inv_mem_blockLevi hM
  have hgi := (SymmetricComplexGL N).K.inv_mem hg
  have hmi := inv_mem_blockLevi hm
  rw [th_eq hg]
  have htt' : tt ((AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ * y * g) = tt y := by
    rw [hadd _ _ (by rw [Units.val_mul]; exact mul_mem_blockLevi hM' hy) hm, hadd _ _ hM' hy, htt _ hK' hM', htt g hg hm]; ring
  have hB := Bf_mul_mul w I hk S hK' hg hM' hm htt'
  have s1 : ∀ j, phi w (AuxHomotopyOperator w I k S tt) (HermitianBasisMatrix₂ j) ((AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ * y * g) = phi w (AuxHomotopyOperator w I k S tt) (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) (HermitianBasisMatrix₂ j)) y := fun j => by
    simp only [phi]
    rw [hB]
    exact trace_IJ_ev_kA_conj w hg (hermitian_conjTranspose_Yv j) _
  have s2 := casimir_sum_groupConjMatrix_invariant (fQ w (AuxHomotopyOperator w I k S tt) (Pr ∘ₗ CgL (AntidiagonalPermGL N) ∘ₗ CgL (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹) y) hK
  have l : ∀ i, fQ w (AuxHomotopyOperator w I k S tt) (Pr ∘ₗ CgL (AntidiagonalPermGL N) ∘ₗ CgL (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹) y (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) =
      phi w (AuxHomotopyOperator w I k S tt) (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) y • Pr (rv (HermitianBasisMatrix₂ i)) := fun i => by
    show phi w (AuxHomotopyOperator w I k S tt) (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) y • Pr (GroupConjMatrix (AntidiagonalPermGL N) (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)))) = _
    rw [Cg_cancel]
  have r : ∀ i, fQ w (AuxHomotopyOperator w I k S tt) (Pr ∘ₗ CgL (AntidiagonalPermGL N) ∘ₗ CgL (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹) y (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ i) =
      phi w (AuxHomotopyOperator w I k S tt) (HermitianBasisMatrix₂ i) y • GroupConjMatrix g⁻¹ (Pr (rv (HermitianBasisMatrix₂ i))) := fun i => by
    show phi w (AuxHomotopyOperator w I k S tt) (HermitianBasisMatrix₂ i) y • Pr (GroupConjMatrix (AntidiagonalPermGL N) (GroupConjMatrix (AntidiagonalPermGL N * g * AntidiagonalPermGL N)⁻¹ (HermitianBasisMatrix₂ i))) = _
    rw [hPr g⁻¹ hgi hmi _ (conjTranspose_rv_of_hermitian (hermitian_conjTranspose_Yv i)), ← Cg_mul, J_mul_conj_inv, Cg_mul]
  simp only [l, r] at s2
  simp only [projectedVectorField, s1]
  rw [s2]
  simp only [GroupConjMatrix, inv_inv, Matrix.mul_neg, Matrix.neg_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
theorem abs_ip_xiM_le {N : ℕ} {I : Finset ℕ} {Z : Mx N} (h : ∀ a b, ‖Z a b‖ ≤ 1) : |ip (xiM (dI I : Fin N → ℝ)) Z| ≤ N := by
  rw [ip_eq_re_trace_of_hermitian (xiM_conjTranspose _)]
  have e : (xiM (dI I : Fin N → ℝ) * Z).trace = ∑ a, (dI I a : ℂ) * Z a a := by
    simp [trace, xiM, diagonal_mul]
  rw [e, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ a ∈ (Finset.univ : Finset (Fin N)), |((dI I a : ℂ) * Z a a).re| ≤ 1 := fun a _ => by
    rw [Complex.re_ofReal_mul, abs_mul]
    exact mul_le_one₀ (abs_dI_le_one a) (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (h a a))
  simpa using Finset.sum_le_sum this
theorem locLem_of (hE : EqvP) (hBd : TwistedConstantTermBound) : ∀ N, TwistedTraceFormula.C.LocLem' (N := N) := by
  intro N δ _ _ w I hI hne r
  obtain ⟨hν, tt, hs, had, hder, hK, Ct, hCt, hct⟩ := tFun N I hI hne
  obtain ⟨Pr, aP, p1, p2, p3, p4, p5, p6, p7⟩ := existsLeviHermitianProjection_holds N I hI
  have hL : ∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → (∀ a b, ‖Z.1 a b‖ ≤ 1) → ∃ l : ℝ, |l| ≤ (N : ℝ) / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) ∧
      HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s)) l 0 := fun Z hZ hu => by
    refine ⟨_, ?_, hder Z hZ⟩
    rw [abs_div, abs_of_pos hν]
    exact div_le_div_of_nonneg_right (abs_ip_xiM_le hu) hν.le
  obtain ⟨Cb, hCb, hbd⟩ := hBd bdMul bdStep parametricIntegralSmooth_holds N δ w I hI r Ct _ Pr hCt
  refine ⟨2 + Ct + Cb, fun R B k hR hk hb hB => ?_⟩
  have B0 : 0 ≤ B := (ChainKernelIdentities.kernelDerivativeSupNorm_nonneg r k).trans hB
  have R0 : 0 ≤ R := by linarith
  have hρ : 0 ≤ Ct * R := by positivity
  have hsup : ∀ m' : GC N, inM I m'.val → Fn I k m' ≠ 0 → |tt m'| ≤ Ct * R := fun m' hm' hn =>
    hct R hR m' hm' (Fn_ne hb hm' hn)
  have hBs := smoothMatrixEntries_Bf w hk.1 parametricIntegralSmooth_holds hs (I := I) (S := Ct * R + 1) (by linarith)
  refine ⟨projectedVectorField w (AuxHomotopyOperator w I k (Ct * R + 1) tt) Pr, ⟨fun T x _ => ?_, fun y => psi_val w p2 _ y, fun g hg hgm y hy => ?_, fun y hy h => ?_, fun T hT => ?_⟩,
    fun m hm => cT_fk_eq_dv_psiF w hk hI parametricIntegralSmooth_holds hs had hder hν hρ hsup p1 p2 p4 p6 hm⟩
  · obtain ⟨F, h1, h2⟩ := smooth_trace_mul_projectedVectorField w hBs Pr T x
    exact ⟨F, h1, h2.mono fun y h _ => h⟩
  · exact hE N δ w I hI k tt _ Pr hk.1 parametricIntegralSmooth_holds (by linarith) had hK p7 g hg hgm y hy
  · have b := psi_supp w (by linarith) hb hy h
    have e : R + (Ct * R + 1) ≤ (2 + Ct + Cb) * R := by nlinarith
    exact fun a c => ⟨(b a c).1.trans (Real.exp_le_exp.2 e), (b a c).2.trans (Real.exp_le_exp.2 e)⟩
  · intro l hl hU x hx
    refine (hbd R B k tt hR hk hb hB hs had hL T hT l hl hU x hx).trans ?_
    have e1 : Cb ≤ 2 + Ct + Cb := by linarith
    have e2 : Real.exp (Cb * R) ≤ Real.exp ((2 + Ct + Cb) * R) := Real.exp_le_exp.2 (by nlinarith)
    have := mul_le_mul e1 e2 (Real.exp_pos _).le (by linarith)
    exact mul_le_mul_of_nonneg_right this B0
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
namespace TwistedTraceFormula.C
theorem locLem' : ∀ N, TwistedTraceFormula.C.LocLem' (N := N) := TwistedTraceFormula.ArchimedeanBlockDecomposition.locLem_of TwistedTraceFormula.ArchimedeanBlockDecomposition.eqvP TwistedTraceFormula.ArchimedeanBlockDecomposition.bdP
end TwistedTraceFormula.C
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
def cVContinuousLinearMap (I I' : Finset ℕ) : ComplexMatrixSpace N →L[ℝ] (RelativeUnipotentIndex N I I' → ℂ) := LinearMap.toContinuousLinearMap
  { toFun := cV I I', map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def TwoSidedMulDet (I I' : Finset ℕ) (q : ComplexMatrixSpace N × ComplexMatrixSpace N) : ℝ := LinearMap.det (Lin I I' q.1 q.2)
theorem contDiff_one_PD : ContDiff ℝ 1 (TwoSidedMulDet (N := N) I I') := by
  classical
  let b := Module.finBasis ℝ (RelativeUnipotentIndex N I I' → ℂ)
  have e : TwoSidedMulDet (N := N) I I' = fun q => Matrix.det (LinearMap.toMatrix b b (Lin I I' q.1 q.2)) :=
    funext fun q => (LinearMap.det_toMatrix b _).symm
  have ent : ∀ i j, ContDiff ℝ 1 fun q : ComplexMatrixSpace N × ComplexMatrixSpace N => LinearMap.toMatrix b b (Lin I I' q.1 q.2) i j := fun i j => by
    have h : (fun q : ComplexMatrixSpace N × ComplexMatrixSpace N => LinearMap.toMatrix b b (Lin I I' q.1 q.2) i j) =
        fun q => LinearMap.toContinuousLinearMap (b.coord i) (cVContinuousLinearMap I I' (q.1 * sV I I' (b j) * q.2)) := by
      funext q
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [h]
    exact (ContinuousLinearMap.contDiff _).comp ((ContinuousLinearMap.contDiff _).comp
      ((contDiff_fst.mul contDiff_const).mul contDiff_snd))
  rw [e]
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ent _ _)
theorem PD_apply_one : TwoSidedMulDet (N := N) I I' (1, 1) = 1 := by
  simp [TwoSidedMulDet, Lin_one]
theorem dA_eq_abs_twoSidedMulDet (g : GC N) : dA I I' g = |TwoSidedMulDet I I' (g.val, (g⁻¹).val)| := rfl
theorem dA_one_eq_one : dA I I' (1 : GC N) = 1 := by
  have : dA I I' (1 : GC N) = |TwoSidedMulDet (N := N) I I' (1, 1)| := by rw [dA_eq_abs_twoSidedMulDet]; simp
  rw [this, PD_apply_one, abs_one]
theorem blockFactor_mul (hI : I ⊆ I') {g h : GC N} (hg : isBlockDiagonalFor I' g.val) (hh : isBlockDiagonalFor I' h.val) : dA I I' (g * h) = dA I I' g * dA I I' h := by
  have e : Lin I I' (g * h).val ((g * h)⁻¹).val = Lin I I' g.val (g⁻¹).val ∘ₗ Lin I I' h.val (h⁻¹).val :=
    LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, Lin_comp hI hh (FundamentalDomainFolding.blockDiagonal_inv₂ hh), _root_.mul_inv_rev]; rfl
  rw [dA, e, LinearMap.det_comp, abs_mul]; rfl
theorem dA_pos_of_blkM (hI : I ⊆ I') {g : GC N} (hg : isBlockDiagonalFor I' g.val) : 0 < dA I I' g :=
  abs_pos.2 (LinearEquiv.isUnit_det' (adE hI g hg)).ne_zero
theorem blk_pow {g : GC N} (hg : isBlockDiagonalFor I' g.val) (k : ℕ) : isBlockDiagonalFor I' (g ^ k).val := by
  induction k with
  | zero => simpa using FundamentalDomainFolding.blockDiagonal_one₄
  | succ k ih => rw [pow_succ]; exact FundamentalDomainFolding.blockDiagonal_mul₄ ih hg
theorem dA_pow_of_blkM (hI : I ⊆ I') {g : GC N} (hg : isBlockDiagonalFor I' g.val) (k : ℕ) : dA I I' (g ^ k) = dA I I' g ^ k := by
  induction k with
  | zero => simpa using dA_one_eq_one
  | succ k ih => rw [pow_succ, blockFactor_mul hI (blk_pow hg k) hg, ih, pow_succ]
theorem dA_eq_one_of_mem_K (hI : I ⊆ I') {g : GC N} (hk : g ∈ (SymmetricComplexGL N).K) (hg : isBlockDiagonalFor I' g.val) : dA I I' g = 1 := by
  have hc : Continuous fun g : GC N => dA I I' g := by
    have : Continuous fun g : GC N => (g.val, (g⁻¹).val) := Units.continuous_val.prodMk (Units.continuous_val.comp continuous_inv)
    exact ((contDiff_one_PD (N := N) (I := I) (I' := I')).continuous.comp this).abs
  obtain ⟨C, hC⟩ := ((SymmetricComplexGL N).cpt.image hc).isBounded.exists_norm_le
  have hb : ∀ z ∈ (SymmetricComplexGL N).K, dA I I' z ≤ C := fun z hz => (le_abs_self _).trans (hC _ ⟨z, hz, rfl⟩)
  have h0 := dA_pos_of_blkM hI hg
  have hi : isBlockDiagonalFor I' (g⁻¹).val := FundamentalDomainFolding.blockDiagonal_inv₂ hg
  have h1 : dA I I' g * dA I I' g⁻¹ = 1 := by rw [← blockFactor_mul hI hg hi, mul_inv_cancel, dA_one_eq_one]
  have p1 : ∀ k : ℕ, dA I I' g ^ k ≤ C := fun k => by
    rw [← dA_pow_of_blkM hI hg]
    exact hb _ (pow_mem hk k)
  have p2 : ∀ k : ℕ, dA I I' g⁻¹ ^ k ≤ C := fun k => by
    rw [← dA_pow_of_blkM hI hi]
    exact hb _ (pow_mem (inv_mem hk) k)
  rcases lt_trichotomy (dA I I' g) 1 with q | q | q
  · have q' : 1 < dA I I' g⁻¹ := by
      by_contra h
      push Not at h
      have : dA I I' g * dA I I' g⁻¹ < 1 := by nlinarith [dA_pos_of_blkM hI hi]
      linarith
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt C q'
    exact absurd (p2 k) (not_le.2 hk')
  · exact q
  · obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt C q
    exact absurd (p1 k) (not_le.2 hk')
theorem ctl_twisted_invariant (hI : I ⊆ I') {φ : GC N → ℂ} {a g y : GC N} (hg : isBlockDiagonalFor I' g.val) (hd : dA I I' g = 1) (hy : inM I' y.val)
    (h : ∀ z : GC N, inM I z.val → φ (a * z * g) = φ z) : complexRelativeConstantTerm I I' φ (a * y * g) = complexRelativeConstantTerm I I' φ y := by
  rw [ctl_eq_integral, ctl_eq_integral]
  have e : ∀ u, φ (a * y * g * unipotentOfCoordinates I I' u) = (fun v => φ (y * unipotentOfCoordinates I I' v)) (adE hI g hg u) := fun u => by
    have hz : inM I (y * unipotentOfCoordinates I I' (adE hI g hg u)).val := FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS (unipotentOfCoordinates_mem _))
    show _ = φ (y * unipotentOfCoordinates I I' (adE hI g hg u))
    rw [← h _ hz, mul_assoc (a * y), mul_unipotentOfCoordinates hI g hg]
    simp only [mul_assoc]
  simp only [e]
  refine (int_adE hI g hg (fun v => φ (y * unipotentOfCoordinates I I' v))).trans ?_
  rw [hd]
  simp
def ConjDetAlongExp (I I' : Finset ℕ) (Z : (SymmetricComplexGL N).g) (t : ℝ) : ℝ := TwoSidedMulDet I I' (((SymmetricComplexGL N).ex Z t).val, (((SymmetricComplexGL N).ex Z t)⁻¹).val)
theorem dW (hI : I ⊆ I') : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : (SymmetricComplexGL N).g, (∀ a b, ‖Z.1 a b‖ ≤ 1) →
    ∃ c : ℝ, |c| ≤ C ∧ HasDerivAt (fun t => (dA I I' ((SymmetricComplexGL N).ex Z t))⁻¹) c 0 := by
  set l := fderiv ℝ (TwoSidedMulDet (N := N) I I') (1, 1) with hl
  have hP : HasFDerivAt (TwoSidedMulDet (N := N) I I') l (1, 1) := ((contDiff_one_PD.differentiable one_ne_zero) _).hasFDerivAt
  have hlc : Continuous fun X : ComplexMatrixSpace N => l (X, -X) := l.continuous.comp (continuous_id.prodMk continuous_neg)
  obtain ⟨C, hC⟩ := (isCompact_box₂ (N := N) 1).exists_bound_of_continuousOn hlc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun Z hZ => ?_⟩
  have c1 : HasDerivAt (fun t => ((SymmetricComplexGL N).ex Z t).val) Z.1 0 := by
    have := (SymmetricComplexGL N).toLG.ex_d Z 0
    rw [(SymmetricComplexGL N).toLG.ex_zero, map_one, one_mul] at this
    exact this
  have c2 : HasDerivAt (fun t => (((SymmetricComplexGL N).ex Z t)⁻¹).val) (-Z.1) 0 := by
    have := (SymmetricComplexGL N).toLG.ex_d (-Z) 0
    rw [(SymmetricComplexGL N).toLG.ex_zero, map_one, one_mul] at this
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show _ = ((SymmetricComplexGL N).toLG.r ((SymmetricComplexGL N).toLG.ex (-Z) t))
    rw [(SymmetricComplexGL N).toLG.ex_neg]; rfl
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  have c0 : ((1, 1) : ComplexMatrixSpace N × ComplexMatrixSpace N) = (fun t => (((SymmetricComplexGL N).ex Z t).val, (((SymmetricComplexGL N).ex Z t)⁻¹).val)) 0 := by
    simp [e0]
  have hD : HasDerivAt (ConjDetAlongExp I I' Z) (l (Z.1, -Z.1)) 0 := hP.comp_hasDerivAt_of_eq (0 : ℝ) (c1.prodMk c2) c0
  have D0 : ConjDetAlongExp I I' Z 0 = 1 := by
    rw [ConjDetAlongExp, e0]
    simpa using PD_apply_one (N := N) (I := I) (I' := I')
  have hi := hD.inv (by rw [D0]; exact one_ne_zero)
  rw [D0] at hi
  refine ⟨_, ?_, hi.congr_of_eventuallyEq ?_⟩
  · have e1 : ‖l (Z.1, -Z.1)‖ ≤ C := hC _ hZ
    rw [one_pow, div_one, abs_neg]
    exact (le_max_left C 0).trans' e1
  · have pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ConjDetAlongExp I I' Z t :=
      hD.continuousAt.eventually (lt_mem_nhds (by rw [D0]; exact one_pos))
    refine pos.mono fun t ht => ?_
    have e : dA I I' ((SymmetricComplexGL N).ex Z t) = ConjDetAlongExp I I' Z t := abs_of_pos ht
    simp only [e]
    rfl
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem hasDerivAt_ex_val (Z : (SymmetricComplexGL N).g) (t : ℝ) : HasDerivAt (fun t => ((SymmetricComplexGL N).ex Z t).val) (((SymmetricComplexGL N).ex Z t).val * Z.1) t :=
  (SymmetricComplexGL N).toLG.ex_d Z t
theorem ex0 (Z : (SymmetricComplexGL N).g) : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
theorem curveF {F : ComplexMatrixSpace N → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (X : ComplexMatrixSpace N) (Z : (SymmetricComplexGL N).g) (t : ℝ) :
    HasDerivAt (fun t => F (X * ((SymmetricComplexGL N).ex Z t).val)) (fderiv ℝ F (X * ((SymmetricComplexGL N).ex Z t).val) (X * ((SymmetricComplexGL N).ex Z t).val * Z.1)) t := by
  have h1 : HasFDerivAt F (fderiv ℝ F (X * ((SymmetricComplexGL N).ex Z t).val)) (X * ((SymmetricComplexGL N).ex Z t).val) :=
    ((hF.differentiable (by simp)) _).hasFDerivAt
  have h2 : HasDerivAt (fun t => X * ((SymmetricComplexGL N).ex Z t).val) (X * (((SymmetricComplexGL N).ex Z t).val * Z.1)) t := (hasDerivAt_ex_val Z t).const_mul X
  have := h1.comp_hasDerivAt t h2
  rwa [← Matrix.mul_assoc] at this
theorem ball_closed (R : ℝ) : IsClosed {g : GC N | memExpEntryBall R g} := by
  have e : {g : GC N | memExpEntryBall R g} = ⋂ (a : Fin N) (b : Fin N), ({g : GC N | ‖g.val a b‖ ≤ Real.exp R} ∩ {g : GC N | ‖(g⁻¹).val a b‖ ≤ Real.exp R}) := by
    ext g
    simp [memExpEntryBall]
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_
  · exact isClosed_le (Units.continuous_val.matrix_elem a b).norm continuous_const
  · exact isClosed_le ((Units.continuous_val.comp continuous_inv).matrix_elem a b).norm continuous_const
theorem contDiff_fderiv_apply₂ {F : ComplexMatrixSpace N → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) fun q : ComplexMatrixSpace N × ComplexMatrixSpace N => fderiv ℝ F q.1 q.2 :=
  ContDiff.fderiv_apply (f := fun _ : ComplexMatrixSpace N × ComplexMatrixSpace N => F) (hF.comp contDiff_snd) contDiff_fst contDiff_snd (by simp)
theorem Rp_dR_fderiv {φ : GC N → ℂ} {F : ComplexMatrixSpace N → ℂ} {R : ℝ} (h : IsComplexLevelData I R φ F) {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1) :
    IsComplexLevelData I R (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) (fun X => fderiv ℝ F X (X * Z.1)) where
  sm := (contDiff_fderiv_apply₂ h.sm).comp (contDiff_id.prodMk (contDiff_id.mul contDiff_const))
  eq y hy := by
    have e : (fun t => φ (y * (SymmetricComplexGL N).ex Z t)) = fun t => F (y.val * ((SymmetricComplexGL N).ex Z t).val) := funext fun t =>
      h.eq _ (FundamentalDomainFolding.blockDiagonal_mul₄ hy (ComplexConstantTerm.ex_M hZ t))
    have d := curveF h.sm y.val Z 0
    rw [ex0] at d
    simp only [Units.val_one, Matrix.mul_one] at d
    show deriv (fun t => φ (y * (SymmetricComplexGL N).ex Z t)) 0 = _
    rw [e]
    exact d.deriv
  sup y hy hne := by
    by_contra q
    apply hne
    have c : Continuous fun t => y * (SymmetricComplexGL N).ex Z t := continuous_const.mul (ComplexConstantTerm.continuous_ex₂ Z)
    have o : ∀ᶠ t in 𝓝 (0 : ℝ), ¬ memExpEntryBall R (y * (SymmetricComplexGL N).ex Z t) := by
      refine c.continuousAt.eventually ((ball_closed R).isOpen_compl.mem_nhds ?_)
      show ¬ memExpEntryBall R (y * (SymmetricComplexGL N).ex Z 0)
      rwa [ex0, mul_one]
    have z : (fun t => φ (y * (SymmetricComplexGL N).ex Z t)) =ᶠ[𝓝 0] fun _ => 0 := o.mono fun t ht => by
      by_contra q'
      exact ht (h.sup _ (FundamentalDomainFolding.blockDiagonal_mul₄ hy (ComplexConstantTerm.ex_M hZ t)) q')
    show deriv (fun t => φ (y * (SymmetricComplexGL N).ex Z t)) 0 = 0
    rw [z.deriv_eq]; simp
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem cont_ex (Z : (SymmetricComplexGL N).g) : Continuous fun t => ((SymmetricComplexGL N).ex Z t).val := Units.continuous_val.comp (ComplexConstantTerm.continuous_ex₂ Z)
theorem continuous_ex_inv_val (Z : (SymmetricComplexGL N).g) : Continuous fun t => (((SymmetricComplexGL N).ex Z t)⁻¹).val :=
  Units.continuous_val.comp (ComplexConstantTerm.continuous_ex₂ Z).inv
def Kv (I I' : Finset ℕ) (x : GC N) (Z : (SymmetricComplexGL N).g) (R : ℝ) : Set (RelativeUnipotentIndex N I I' → ℂ) :=
  (fun p : ℝ × ComplexMatrixSpace N => cVContinuousLinearMap I I' ((x⁻¹).val * p.2 * (((SymmetricComplexGL N).ex Z p.1)⁻¹).val - 1)) '' (Set.Icc (-1) 1 ×ˢ InvertibleMatrixBall (Real.exp R))
theorem isCompact_Kv (x : GC N) (Z : (SymmetricComplexGL N).g) (R : ℝ) : IsCompact (Kv I I' x Z R) := by
  refine (isCompact_Icc.prod (isCompact_Cb _)).image ?_
  exact (cVContinuousLinearMap I I').continuous.comp (((continuous_const.mul continuous_snd).mul ((continuous_ex_inv_val Z).comp continuous_fst)).sub continuous_const)
theorem mem_coordinateSet_of_memExpEntryBall {x : GC N} {Z : (SymmetricComplexGL N).g} {R t : ℝ} {v : RelativeUnipotentIndex N I I' → ℂ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hb : memExpEntryBall R (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t)) : v ∈ Kv I I' x Z R := by
  refine ⟨(t, (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t).val), ⟨ht, mem_minorNorms_of_mem_ball hb⟩, ?_⟩
  have e : (x⁻¹).val * (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t).val * (((SymmetricComplexGL N).ex Z t)⁻¹).val = (unipotentOfCoordinates I I' v).val := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  show cV I I' (_ - 1) = v
  rw [e, cV_unipotentOfCoordinates_sub_one]
theorem hasDerivAt_unipotent_integral {φ : GC N → ℂ} {F : ComplexMatrixSpace N → ℂ} {R : ℝ} (h : IsComplexLevelData I R φ F) (hI : I ⊆ I') (x : GC N) (hx : inM I' x.val) {Z : (SymmetricComplexGL N).g}
    (hZ : inM I' Z.1) : HasDerivAt (fun t => ∫ v, φ (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t)) (complexRelativeConstantTerm I I' (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) x) 0 := by
  set A : (RelativeUnipotentIndex N I I' → ℂ) → ComplexMatrixSpace N := fun v => (x * unipotentOfCoordinates I I' v).val with hA
  have hAc : Continuous A := Units.continuous_val.comp (continuous_const.mul continuous_unipotentOfCoordinates)
  set Ψ : ℝ → (RelativeUnipotentIndex N I I' → ℂ) → ℂ := fun t v => F (A v * ((SymmetricComplexGL N).ex Z t).val) with hΨ
  set Ψ' : ℝ → (RelativeUnipotentIndex N I I' → ℂ) → ℂ := fun t v => fderiv ℝ F (A v * ((SymmetricComplexGL N).ex Z t).val) (A v * ((SymmetricComplexGL N).ex Z t).val * Z.1) with hΨ'
  have hm : ∀ t v, inM I (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t).val := fun t v =>
    FundamentalDomainFolding.blockDiagonal_mul₄ (FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hx) (blkM_of_mem_NS (unipotentOfCoordinates_mem v))) (blockDiagonal_mono₂ hI (ComplexConstantTerm.ex_M hZ t))
  have e1 : ∀ t v, φ (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t) = Ψ t v := fun t v => h.eq _ (hm t v)
  have cM : Continuous fun p : ℝ × (RelativeUnipotentIndex N I I' → ℂ) => A p.2 * ((SymmetricComplexGL N).ex Z p.1).val :=
    (hAc.comp continuous_snd).mul ((cont_ex Z).comp continuous_fst)
  have cΨ : Continuous fun p : ℝ × (RelativeUnipotentIndex N I I' → ℂ) => Ψ p.1 p.2 := h.sm.continuous.comp cM
  have cΨ' : Continuous fun p : ℝ × (RelativeUnipotentIndex N I I' → ℂ) => Ψ' p.1 p.2 :=
    (contDiff_fderiv_apply₂ h.sm).continuous.comp (cM.prodMk (cM.mul continuous_const))
  have Kc := isCompact_Kv (I := I) (I' := I') x Z R
  have z : ∀ v, v ∉ Kv I I' x Z R → ∀ t ∈ Set.Icc (-1 : ℝ) 1, Ψ t v = 0 := fun v hv t ht => by
    rw [← e1]
    by_contra q
    exact hv (mem_coordinateSet_of_memExpEntryBall ht (h.sup _ (hm t v) q))
  have dv : ∀ t v, HasDerivAt (fun s => Ψ s v) (Ψ' t v) t := fun t v => curveF h.sm (A v) Z t
  have bI : ∀ t ∈ Metric.ball (0 : ℝ) 1, t ∈ Set.Icc (-1 : ℝ) 1 := fun t ht => by
    have := abs_lt.1 (by simpa using ht : |t| < 1)
    exact ⟨this.1.le, this.2.le⟩
  have z' : ∀ v, v ∉ Kv I I' x Z R → ∀ t ∈ Metric.ball (0 : ℝ) 1, Ψ' t v = 0 := fun v hv t ht => by
    have h0 : HasDerivAt (fun s => Ψ s v) 0 t := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs => z v hv s (bI s hs))
    exact (dv t v).unique h0
  obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod Kc).exists_bound_of_continuousOn cΨ'.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := Ψ) (F' := Ψ') (x₀ := (0 : ℝ))
    (s := Metric.ball 0 1) (bound := (Kv I I' x Z R).indicator fun _ => Mb) (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun t => (cΨ.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
    ((cΨ.comp (Continuous.prodMk_right 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro Kc fun v hv => z v hv 0 ⟨by norm_num, by norm_num⟩))
    (cΨ'.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    (.of_forall fun v t ht => by
      by_cases hv : v ∈ Kv I I' x Z R
      · rw [Set.indicator_of_mem hv]
        exact hMb (t, v) ⟨bI t ht, hv⟩
      · rw [Set.indicator_of_notMem hv, z' v hv t ht, norm_zero])
    ((integrable_indicator_iff Kc.measurableSet).2 (continuousOn_const.integrableOn_compact Kc))
    (.of_forall fun v t _ => dv t v)
  have e2 : (fun t => ∫ v, φ (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t)) = fun t => ∫ v, Ψ t v := funext fun t => by simp only [e1]
  rw [e2]
  have e3 : complexRelativeConstantTerm I I' (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) x = ∫ v, Ψ' 0 v := by
    rw [ctl_eq_integral]
    refine integral_congr_ae (.of_forall fun v => ?_)
    have hv : inM I (x * unipotentOfCoordinates I I' v).val := FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hx) (blkM_of_mem_NS (unipotentOfCoordinates_mem v))
    have := (Rp_dR_fderiv h (blockDiagonal_mono₂ hI hZ)).eq _ hv
    simp only [hΨ', ex0, Units.val_one, Matrix.mul_one]
    exact this
  rw [e3]
  exact key.2
theorem hasDerivAt_ctl_oneParameter {φ : GC N → ℂ} {F : ComplexMatrixSpace N → ℂ} {R : ℝ} (h : IsComplexLevelData I R φ F) (hI : I ⊆ I') (x : GC N) (hx : inM I' x.val) {Z : (SymmetricComplexGL N).g}
    (hZ : inM I' Z.1) {c : ℝ} (hc : HasDerivAt (fun t => (dA I I' ((SymmetricComplexGL N).ex Z t))⁻¹) c 0) :
    HasDerivAt (fun t => complexRelativeConstantTerm I I' φ (x * (SymmetricComplexGL N).ex Z t)) ((c : ℂ) * complexRelativeConstantTerm I I' φ x + complexRelativeConstantTerm I I' (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) x) 0 := by
  have e : ∀ t, complexRelativeConstantTerm I I' φ (x * (SymmetricComplexGL N).ex Z t) = (dA I I' ((SymmetricComplexGL N).ex Z t))⁻¹ • ∫ v, φ (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t) := fun t => by
    have hb : isBlockDiagonalFor I' ((SymmetricComplexGL N).ex Z t).val := ComplexConstantTerm.ex_M hZ t
    rw [ctl_eq_integral, ← int_adE hI _ hb (fun v => φ (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t))]
    refine integral_congr_ae (.of_forall fun u => ?_)
    show φ (x * (SymmetricComplexGL N).ex Z t * unipotentOfCoordinates I I' u) = φ (x * unipotentOfCoordinates I I' (adE hI _ hb u) * (SymmetricComplexGL N).ex Z t)
    rw [mul_assoc, mul_unipotentOfCoordinates hI _ hb, mul_assoc]
  have h0 := hc.smul (hasDerivAt_unipotent_integral h hI x hx hZ)
  have e0 : (dA I I' ((SymmetricComplexGL N).ex Z 0))⁻¹ = 1 := by rw [ex0, dA_one_eq_one, inv_one]
  have e1 : ∫ v, φ (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z 0) = complexRelativeConstantTerm I I' φ x := by
    rw [ctl_eq_integral, ex0]; simp
  simp only [e0, e1, one_smul] at h0
  have e2 : (fun t => complexRelativeConstantTerm I I' φ (x * (SymmetricComplexGL N).ex Z t)) = fun t => (dA I I' ((SymmetricComplexGL N).ex Z t))⁻¹ • ∫ v, φ (x * unipotentOfCoordinates I I' v * (SymmetricComplexGL N).ex Z t) := funext e
  rw [e2, add_comm, ← Complex.real_smul]
  exact h0
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
theorem ball_proj {R : ℝ} {y n : GC N} (hy : inM I' y.val) (hn : n ∈ RelativeUnipotentSubgroup ℂ I I') (h : memExpEntryBall R (y * n)) : memExpEntryBall R y := fun a b => by
  by_cases e : bk I' a = bk I' b
  · refine ⟨?_, ?_⟩
    · rw [← mul_blk (I := I) hy hn e]; exact (h a b).1
    · rw [← inv_blk hy hn e]; exact (h a b).2
  · have e1 : y.val a b = 0 := hy a b e
    have e2 : (y⁻¹).val a b = 0 := FundamentalDomainFolding.blockDiagonal_inv₂ hy a b e
    rw [e1, e2, norm_zero]
    exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩
theorem exists_ne_zero_of_ctl_ne_zero {φ : GC N → ℂ} {y : GC N} (h : complexRelativeConstantTerm I I' φ y ≠ 0) : ∃ u, φ (y * unipotentOfCoordinates I I' u) ≠ 0 := by
  by_contra q
  push Not at q
  exact h (by rw [ctl_eq_integral]; simp [q])
theorem ballR_of_ctl_ne_zero {φ : GC N → ℂ} {R : ℝ} (hI : I ⊆ I') (hs : ∀ y : GC N, inM I y.val → φ y ≠ 0 → memExpEntryBall R y) {y : GC N}
    (hy : inM I' y.val) (h : complexRelativeConstantTerm I I' φ y ≠ 0) : memExpEntryBall R y := by
  obtain ⟨u, hu⟩ := exists_ne_zero_of_ctl_ne_zero h
  exact ball_proj hy (unipotentOfCoordinates_mem u) (hs _ (FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS (unipotentOfCoordinates_mem u))) hu)
theorem entries_le {R : ℝ} {y : GC N} {u : RelativeUnipotentIndex N I I' → ℂ} (hy : memExpEntryBall R y) (hz : memExpEntryBall R (y * unipotentOfCoordinates I I' u)) :
    ‖u‖ ≤ N * Real.exp (2 * R) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  have hp : p.1.1 ≠ p.1.2 := fun q => by
    have := p.2.2
    rw [q] at this
    exact lt_irrefl _ this
  have e1 : u p = (unipotentOfCoordinates I I' u).val p.1.1 p.1.2 := by
    have := congrFun (cV_unipotentOfCoordinates_sub_one (N := N) (I := I) (I' := I') u) p
    rw [← this]
    simp [cV, Matrix.sub_apply, one_apply_ne hp]
  have e2 : (unipotentOfCoordinates I I' u).val = (y⁻¹).val * (y * unipotentOfCoordinates I I' u).val := by
    rw [← Units.val_mul]; simp
  rw [e1, e2, mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ c : Fin N, Real.exp R * Real.exp R := Finset.sum_le_sum fun c _ => by
        rw [norm_mul]
        exact mul_le_mul (hy _ _).2 (hz _ _).1 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Real.exp_add, two_mul]
theorem norm_ctl_le_exp (hI : I ⊆ I') : ∃ C : ℝ, 0 < C ∧ ∀ (R B : ℝ) (φ : GC N → ℂ), 0 ≤ R → 0 ≤ B →
    (∀ y : GC N, inM I y.val → φ y ≠ 0 → memExpEntryBall R y) → (∀ y : GC N, inM I y.val → ‖φ y‖ ≤ B) →
    ∀ y : GC N, inM I' y.val → ‖complexRelativeConstantTerm I I' φ y‖ ≤ C * Real.exp (C * R) * B := by
  set d := Module.finrank ℝ (RelativeUnipotentIndex N I I' → ℂ) with hd
  set V := (volume : Measure (RelativeUnipotentIndex N I I' → ℂ)) (Metric.ball 0 1) with hV
  have hVT : V ≠ ⊤ := measure_ball_lt_top.ne
  set C : ℝ := (N : ℝ) ^ d * V.toReal + 2 * d + 1 with hC
  have v0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
  refine ⟨C, by positivity, fun R B φ hR hB hs hb y hy => ?_⟩
  have C0 : 0 ≤ C := by positivity
  by_cases h0 : complexRelativeConstantTerm I I' φ y = 0
  · rw [h0, norm_zero]; positivity
  have hyb := ballR_of_ctl_ne_zero hI hs hy h0
  set ρ := (N : ℝ) * Real.exp (2 * R) with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have hm : ∀ u, inM I (y * unipotentOfCoordinates I I' u).val := fun u => FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS (unipotentOfCoordinates_mem u))
  have vS : (volume : Measure (RelativeUnipotentIndex N I I' → ℂ)) (Metric.closedBall 0 ρ) = ENNReal.ofReal (ρ ^ d) * V :=
    Measure.addHaar_closedBall _ _ ρ0
  have vT : (volume : Measure (RelativeUnipotentIndex N I I' → ℂ)) (Metric.closedBall 0 ρ) < ⊤ := measure_closedBall_lt_top
  rw [ctl_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall 0 ρ) fun u hu => by
    by_contra q
    exact hu (by simpa using entries_le hyb (hs _ (hm u) q))]
  refine (norm_setIntegral_le_of_norm_le_const vT fun u _ => hb _ (hm u)).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hB
  have e : ((volume : Measure (RelativeUnipotentIndex N I I' → ℂ)).real (Metric.closedBall 0 ρ)) = ρ ^ d * V.toReal := by
    rw [Measure.real, vS, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [e, hρ, mul_pow, ← Real.exp_nat_mul]
  have l1 : (N : ℝ) ^ d * V.toReal ≤ C := by
    have : (0 : ℝ) ≤ 2 * d := by positivity
    linarith
  have l2 : (d : ℝ) * (2 * R) ≤ C * R := by
    have : 2 * (d : ℝ) ≤ C := by
      have : 0 ≤ (N : ℝ) ^ d * V.toReal := by positivity
      linarith
    nlinarith
  calc _ = (N : ℝ) ^ d * V.toReal * Real.exp ((d : ℝ) * (2 * R)) := by ring
    _ ≤ _ := mul_le_mul l1 (Real.exp_le_exp.2 l2) (Real.exp_pos _).le C0
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
structure IsBoundedLevelData (I : Finset ℕ) (R B : ℝ) (m : ℕ) (ψ : GC N → ℂ) : Prop where
  rp : ∃ F, IsComplexLevelData I R ψ F
  bd : HasBoundedLeviDerivs I m ψ B
def ev (I I' : Finset ℕ) (L : List (ℂ × (GC N → ℂ))) (x : GC N) : ℂ := (L.map fun p => p.1 * complexRelativeConstantTerm I I' p.2 x).sum
def wt (L : List (ℂ × (GC N → ℂ))) : ℝ := (L.map fun p => ‖p.1‖).sum
theorem ev_cons (p : ℂ × (GC N → ℂ)) (L : List (ℂ × (GC N → ℂ))) (x : GC N) :
    ev I I' (p :: L) x = p.1 * complexRelativeConstantTerm I I' p.2 x + ev I I' L x := by simp [ev]
theorem wt_cons (p : ℂ × (GC N → ℂ)) (L : List (ℂ × (GC N → ℂ))) : wt (p :: L) = ‖p.1‖ + wt L := by simp [wt]
theorem wt_nonneg (L : List (ℂ × (GC N → ℂ))) : 0 ≤ wt L := by
  induction L with
  | nil => simp [wt]
  | cons p L ih => rw [wt_cons]; positivity
theorem dRl_app (l : List (SymmetricComplexGL N).g) (Z : (SymmetricComplexGL N).g) (ψ : GC N → ℂ) : iteratedRightDeriv (l ++ [Z]) ψ = iteratedRightDeriv l (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z ψ) := by
  induction l with
  | nil => rfl
  | cons W l ih =>
    show UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG W (iteratedRightDeriv (l ++ [Z]) ψ) = UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG W (iteratedRightDeriv l (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z ψ))
    rw [ih]
theorem isBoundedLevelData_dR {R B : ℝ} {m : ℕ} {ψ : GC N → ℂ} (h : IsBoundedLevelData I R B (m + 1) ψ) {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1) (hu : ∀ a b, ‖Z.1 a b‖ ≤ 1) :
    IsBoundedLevelData I R B m (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z ψ) where
  rp := let ⟨F, hF⟩ := h.rp; ⟨_, Rp_dR_fderiv hF hZ⟩
  bd l hl hw x hx := by
    rw [← dRl_app]
    refine h.bd _ (by simpa using hl) (fun W hW => ?_) x hx
    rcases List.mem_append.1 hW with q | q
    · exact hw W q
    · rw [List.mem_singleton.1 q]; exact ⟨hZ, hu⟩
theorem Ad_down {R B : ℝ} {m : ℕ} {ψ : GC N → ℂ} (h : IsBoundedLevelData I R B (m + 1) ψ) : IsBoundedLevelData I R B m ψ :=
  ⟨h.rp, fun l hl => h.bd l (by omega)⟩
theorem step (hI : I ⊆ I') {R B Cz c : ℝ} {m : ℕ} (hCz : 0 ≤ Cz) {Z : (SymmetricComplexGL N).g} (hZ : inM I' Z.1) (hu : ∀ a b, ‖Z.1 a b‖ ≤ 1)
    (hc : |c| ≤ Cz) (hd : HasDerivAt (fun t => (dA I I' ((SymmetricComplexGL N).ex Z t))⁻¹) c 0) (L : List (ℂ × (GC N → ℂ))) :
    (∀ p ∈ L, IsBoundedLevelData I R B (m + 1) p.2) → ∃ L' : List (ℂ × (GC N → ℂ)), wt L' ≤ (1 + Cz) * wt L ∧ (∀ p ∈ L', IsBoundedLevelData I R B m p.2) ∧
      ∀ x : GC N, inM I' x.val → HasDerivAt (fun t => ev I I' L (x * (SymmetricComplexGL N).ex Z t)) (ev I I' L' x) 0 := by
  induction L with
  | nil =>
    intro _
    exact ⟨[], by simp [wt], by simp, fun x _ => by simpa [ev] using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩
  | cons p L ih =>
    intro h
    obtain ⟨L0, w0, a0, d0⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    obtain ⟨F, hF⟩ := hp.rp
    refine ⟨(p.1 * c, p.2) :: (p.1, UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z p.2) :: L0, ?_, ?_, fun x hx => ?_⟩
    · rw [wt_cons, wt_cons, wt_cons]
      have : ‖p.1 * (c : ℂ)‖ ≤ ‖p.1‖ * Cz := by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      show ‖p.1 * (c : ℂ)‖ + (‖p.1‖ + wt L0) ≤ _
      nlinarith [norm_nonneg p.1]
    · intro q hq
      rcases List.mem_cons.1 hq with e | hq
      · rw [e]; exact Ad_down hp
      rcases List.mem_cons.1 hq with e | hq
      · rw [e]; exact isBoundedLevelData_dR hp (blockDiagonal_mono₂ hI hZ) hu
      · exact a0 q hq
    · have h1 := ((hasDerivAt_ctl_oneParameter hF hI x hx hZ hd).const_mul p.1).add (d0 x hx)
      have e : ev I I' ((p.1 * c, p.2) :: (p.1, UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z p.2) :: L0) x =
          p.1 * ((c : ℂ) * complexRelativeConstantTerm I I' p.2 x + complexRelativeConstantTerm I I' (UnitaryBaseChange.rightLieDerivative₂ (SymmetricComplexGL N).toLG Z p.2) x) + ev I I' L0 x := by
        rw [ev_cons, ev_cons]
        simp only
        ring
      rw [e]
      refine h1.congr_of_eventuallyEq (.of_forall fun t => ?_)
      exact ev_cons _ _ _
theorem words (hI : I ⊆ I') {R B Cz : ℝ} (hCz : 0 ≤ Cz) (hW : ∀ Z : (SymmetricComplexGL N).g, (∀ a b, ‖Z.1 a b‖ ≤ 1) →
    ∃ c : ℝ, |c| ≤ Cz ∧ HasDerivAt (fun t => (dA I I' ((SymmetricComplexGL N).ex Z t))⁻¹) c 0) {φ : GC N → ℂ} (l : List (SymmetricComplexGL N).g) :
    (∀ Z ∈ l, inM I' Z.1 ∧ ∀ a b, ‖Z.1 a b‖ ≤ 1) → ∀ m : ℕ, IsBoundedLevelData I R B (m + l.length) φ →
    ∃ L : List (ℂ × (GC N → ℂ)), wt L ≤ (1 + Cz) ^ l.length ∧ (∀ p ∈ L, IsBoundedLevelData I R B m p.2) ∧
      ∀ x : GC N, inM I' x.val → iteratedRightDeriv l (complexRelativeConstantTerm I I' φ) x = ev I I' L x := by
  induction l with
  | nil =>
    intro _ m h
    exact ⟨[(1, φ)], by simp [wt], by simpa using h, fun x _ => by simp [ev, iteratedRightDeriv]⟩
  | cons Z l ih =>
    intro hl m h
    obtain ⟨hZ, hu⟩ := hl Z List.mem_cons_self
    obtain ⟨L, w, a, e⟩ := ih (fun W hW' => hl W (List.mem_cons_of_mem _ hW')) (m + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)
    obtain ⟨c, hc, hd⟩ := hW Z hu
    obtain ⟨L', w', a', d'⟩ := step hI hCz hZ hu hc hd L a
    refine ⟨L', ?_, a', fun x hx => ?_⟩
    · refine w'.trans ?_
      rw [List.length_cons, pow_succ']
      exact mul_le_mul_of_nonneg_left w (by positivity)
    · have e1 : (fun t => iteratedRightDeriv l (complexRelativeConstantTerm I I' φ) (x * (SymmetricComplexGL N).ex Z t)) = fun t => ev I I' L (x * (SymmetricComplexGL N).ex Z t) :=
        funext fun t => e _ (FundamentalDomainFolding.blockDiagonal_mul₄ hx (ComplexConstantTerm.ex_M hZ t))
      show deriv (fun t => iteratedRightDeriv l (complexRelativeConstantTerm I I' φ) (x * (SymmetricComplexGL N).ex Z t)) 0 = _
      rw [e1]
      exact (d' x hx).deriv
theorem ev_le {R B K : ℝ} {L : List (ℂ × (GC N → ℂ))} {x : GC N} (h : ∀ p ∈ L, ‖complexRelativeConstantTerm I I' p.2 x‖ ≤ K) (hK : 0 ≤ K) :
    ‖ev I I' L x‖ ≤ wt L * K := by
  induction L with
  | nil => simp [ev, wt]
  | cons p L ih =>
    rw [ev_cons, wt_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h p List.mem_cons_self) (norm_nonneg _)
theorem BdM_ctl_exp (hI : I ⊆ I') (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R B : ℝ) (φ : GC N → ℂ), 0 ≤ R → 0 ≤ B → IsSmoothAlongLevi I φ →
    (∀ y : GC N, inM I y.val → φ y ≠ 0 → memExpEntryBall R y) → HasBoundedLeviDerivs I r φ B → HasBoundedLeviDerivs I' r (complexRelativeConstantTerm I I' φ) (C * Real.exp (C * R) * B) := by
  obtain ⟨Cz, hCz, hW⟩ := dW (N := N) hI
  obtain ⟨C0, C00, hC0⟩ := norm_ctl_le_exp (N := N) hI
  have p0 : (1 : ℝ) ≤ (1 + Cz) ^ r := one_le_pow₀ (by linarith)
  refine ⟨(1 + Cz) ^ r * C0, by positivity, fun R B φ hR hB hs hsup hb l hl hw x hx => ?_⟩
  obtain ⟨F, hF⟩ := exists_isComplexLevelData hs hsup
  have hA : IsBoundedLevelData I R B (r - l.length + l.length) φ := by
    rw [Nat.sub_add_cancel hl]
    exact ⟨⟨F, hF⟩, hb⟩
  obtain ⟨L, w, a, e⟩ := words hI hCz hW l hw _ hA
  rw [e x hx]
  set K := C0 * Real.exp (C0 * R) * B with hK
  have K0 : 0 ≤ K := by positivity
  have b1 : ∀ p ∈ L, ‖complexRelativeConstantTerm I I' p.2 x‖ ≤ K := fun p hp => by
    obtain ⟨F', hF'⟩ := (a p hp).rp
    exact hC0 R B p.2 hR hB hF'.sup (fun y hy => (a p hp).bd [] (by simp) (by simp) y hy) x hx
  refine (ev_le (R := R) (B := B) b1 K0).trans ?_
  have w' : wt L ≤ (1 + Cz) ^ r := w.trans (pow_le_pow_right₀ (by linarith) hl)
  have e1 : Real.exp (C0 * R) ≤ Real.exp ((1 + Cz) ^ r * C0 * R) := Real.exp_le_exp.2 (by
    have : C0 * R ≤ (1 + Cz) ^ r * (C0 * R) := le_mul_of_one_le_left (by positivity) p0
    linarith [mul_assoc ((1 + Cz) ^ r) C0 R])
  calc wt L * K ≤ (1 + Cz) ^ r * K := mul_le_mul_of_nonneg_right w' K0
    _ = (1 + Cz) ^ r * C0 * Real.exp (C0 * R) * B := by rw [hK]; ring
    _ ≤ _ := by gcongr
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator Convolution
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
def sVContinuousLinearMap (I I' : Finset ℕ) : (RelativeUnipotentIndex N I I' → ℂ) →L[ℝ] ComplexMatrixSpace N := LinearMap.toContinuousLinearMap
  { toFun := sV I I'
    map_add' := fun u v => by
      ext a b
      by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b <;> simp [sV, q]
    map_smul' := fun c u => by
      ext a b
      by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b <;> simp [sV, q] }
theorem SmM_ctl (hI : I ⊆ I') {φ : GC N → ℂ} {R : ℝ} (hs : IsSmoothAlongLevi I φ) (hsup : ∀ y : GC N, inM I y.val → φ y ≠ 0 → memExpEntryBall R y) :
    IsSmoothAlongLevi I' (complexRelativeConstantTerm I I' φ) := by
  intro x hx
  obtain ⟨F, hF⟩ := exists_isComplexLevelData hs hsup
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds x
  set Kb : Set (RelativeUnipotentIndex N I I' → ℂ) := (fun p : GC N × ComplexMatrixSpace N => cVContinuousLinearMap I I' ((p.1⁻¹).val * p.2 - 1)) '' (U ×ˢ InvertibleMatrixBall (Real.exp R)) with hKb
  have Kc : IsCompact Kb := by
    refine (hUc.prod (isCompact_Cb _)).image ?_
    exact (cVContinuousLinearMap I I').continuous.comp
      (((Units.continuous_val.comp (continuous_fst.inv)).mul continuous_snd).sub continuous_const)
  obtain ⟨ρ, hρ⟩ := Kc.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : RelativeUnipotentIndex N I I' → ℂ) := ⟨|ρ| + 1, |ρ| + 2, by positivity, by linarith⟩
  set g : ComplexMatrixSpace N → (RelativeUnipotentIndex N I I' → ℂ) → ℂ := fun p u => (b (-u) : ℂ) * F (p * (1 + sVContinuousLinearMap I I' (-u))) with hg
  have gc : ContDiff ℝ (⊤ : ℕ∞) (fun q : ComplexMatrixSpace N × (RelativeUnipotentIndex N I I' → ℂ) => g q.1 q.2) := by
    refine ContDiff.mul ?_ ?_
    · exact Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_snd.neg)
    · exact hF.sm.comp (contDiff_fst.mul (contDiff_const.add ((sVContinuousLinearMap I I').contDiff.comp contDiff_snd.neg)))
  have hgs : ∀ p, ∀ u, p ∈ (Set.univ : Set (ComplexMatrixSpace N)) → u ∉ Metric.closedBall (0 : RelativeUnipotentIndex N I I' → ℂ) (|ρ| + 2) → g p u = 0 := fun p u _ hu => by
    have : b (-u) = 0 := b.zero_of_le_dist (by
      have := not_le.1 (by simpa using hu : ¬ ‖u‖ ≤ |ρ| + 2)
      show |ρ| + 2 ≤ _
      simpa using this.le)
    simp [hg, this]
  have conv := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (μ := (volume : Measure (RelativeUnipotentIndex N I I' → ℂ))) (n := ⊤)
    (ContinuousLinearMap.mul ℝ ℂ) (s := Set.univ) (v := fun _ : ComplexMatrixSpace N => (0 : RelativeUnipotentIndex N I I' → ℂ)) contDiffOn_const
    (f := fun _ => (1 : ℂ)) (g := g) isOpen_univ (isCompact_closedBall _ _) hgs (locallyIntegrable_const 1) gc.contDiffOn
  refine ⟨_, contDiffOn_univ.1 conv, ?_⟩
  filter_upwards [hU] with y hyU hy
  rw [ctl_eq_integral]
  show _ = ∫ t, (ContinuousLinearMap.mul ℝ ℂ) 1 (g y.val (0 - t))
  simp only [ContinuousLinearMap.mul_apply', one_mul, zero_sub]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have hm : inM I (y * unipotentOfCoordinates I I' u).val := FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS (unipotentOfCoordinates_mem u))
  have e1 : F (y.val * (1 + sVContinuousLinearMap I I' u)) = φ (y * unipotentOfCoordinates I I' u) := (hF.eq _ hm).symm
  show φ (y * unipotentOfCoordinates I I' u) = g y.val (-u)
  simp only [hg, neg_neg]
  rw [e1]
  by_cases q : φ (y * unipotentOfCoordinates I I' u) = 0
  · rw [q, mul_zero]
  have hu : u ∈ Kb := by
    refine ⟨(y, (y * unipotentOfCoordinates I I' u).val), ⟨hyU, mem_minorNorms_of_mem_ball (hsup _ hm q)⟩, ?_⟩
    have e2 : (y⁻¹).val * (y * unipotentOfCoordinates I I' u).val = (unipotentOfCoordinates I I' u).val := by
      rw [← Units.val_mul]; simp
    show cV I I' (_ - 1) = u
    rw [e2, cV_unipotentOfCoordinates_sub_one]
  have hb : b u = 1 := b.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall ((le_abs_self ρ).trans (by linarith)) (hρ hu))
  rw [hb]
  simp
end RelativeConstantTerm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Measure Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
open RelativeConstantTerm
theorem cts : ConstantTermStep := by
  intro E _ _ _ N _ _ I I' i J hS hi h1 h2 hI' hJo hJc ν hν
  have hII : I ⊆ I' := by rw [hI']; exact Finset.subset_union_left
  obtain ⟨c, hc⟩ := cTh_prod (E := E) (N := N) (I := I) (I' := I') ν
  refine ⟨c, fun r => ?_⟩
  obtain ⟨C1, C10, h1⟩ := BdM_ctl_exp (N := N) hII r
  obtain ⟨C2, C20, h2⟩ := norm_finiteConstantTerm_le (N := N) (E := E) hII
  refine ⟨1 + C1 + C2, fun R B t hR hB hL => ?_⟩
  set C := 1 + C1 + C2 with hC
  have R0 : 0 ≤ R := by linarith
  have B0 : 0 ≤ B := by linarith
  have Rle : R ≤ C * R := le_mul_of_one_le_left R0 (by linarith)
  have mono : ∀ C' : ℝ, 0 < C' → C' ≤ C → C' * Real.exp (C' * R) * B ≤ C * Real.exp (C * R) * B := fun C' h0 h => by
    have : Real.exp (C' * R) ≤ Real.exp (C * R) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h R0)
    gcongr
  let t' : ProductTestFunction₄ E N := ⟨fun w => complexRelativeConstantTerm I I' (t.fi w), finiteConstantTerm I I' t.ff⟩
  have flb : ∀ z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), isBlockDiagonalFor I z.val → t.ff z ≠ 0 → fl z ≤ R ∧ fl z⁻¹ ≤ R := fun z hz hn => by
    obtain ⟨a, b⟩ := hL.finite_support_condition z hz hn
    rw [lip_eq] at a
    rw [lip_eq'] at b
    have := c0_nonneg (E := E) (N := N)
    constructor <;> linarith
  refine ⟨t', ?_, fun m hm => ?_, fun w y _ => rfl⟩
  · refine ⟨fun w _ => SmM_ctl hII (hL.sm w trivial) (hL.sup w trivial), fun w _ => ?_, fun w _ y hy hn => ?_,
      fun w _ g hg hgM y hy => ?_, fun j hj hjM y hy => ?_, ?_, fun y hy => ?_, fun y hy hn => ?_, fun k hk y hy => ?_⟩
    · intro l hl hw x hx
      exact (h1 R B (t.fi w) R0 B0 (hL.sm w trivial) (hL.sup w trivial) (hL.bd w trivial) l hl hw x hx).trans (mono _ C10 (by linarith))
    · exact fun a b => by
        have := ballR_of_ctl_ne_zero hII (hL.sup w trivial) hy hn a b
        exact ⟨this.1.trans (Real.exp_le_exp.2 Rle), this.2.trans (Real.exp_le_exp.2 Rle)⟩
    · exact ctl_twisted_invariant hII hgM (dA_eq_one_of_mem_K hII hg hgM) hy fun z hz => hL.inv w trivial g hg hgM z hz
    · have hj' : isBlockDiagonalFor I j.val := blockDiagonal_mono₂ hII hjM
      have l1 : finiteConstantTerm I I' t.ff (j * y * 1) = finiteConstantTerm I I' t.ff y :=
        finiteConstantTerm_mul_mul_eq hII FundamentalDomainFolding.blockDiagonal_one₄ hy (isCompact_singleton (x := (1 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (by simp) (by simp)
          fun z hz => by rw [mul_one]; exact (hL.jinv j hj hj' z hz).1
      have l2 : finiteConstantTerm I I' t.ff (1 * y * j) = finiteConstantTerm I I' t.ff y :=
        finiteConstantTerm_mul_mul_eq hII hjM hy hJc (fun k => pow_mem hj k) (fun k => pow_mem (inv_mem hj) k)
          fun z hz => by rw [one_mul]; exact (hL.jinv j hj hj' z hz).2
      rw [mul_one] at l1
      rw [one_mul] at l2
      exact ⟨l1, l2⟩
    · obtain ⟨Q0, hQ0, hq⟩ := hL.finite_compactSupport
      exact finiteConstTerm_compact_support hII hQ0 hq
    · exact (h2 R B t.ff R0 B0 hL.finite_bound₂ flb y hy).trans (mono _ C20 (by linarith))
    · obtain ⟨n, hn'⟩ := exists_ne_zero_of_finiteConstantTerm_ne_zero hn
      have hz : isBlockDiagonalFor I (y * n.1).val := FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hII hy) (blkM_of_mem_NS n.2)
      obtain ⟨a, b⟩ := hL.finite_support_condition _ hz hn'
      rw [lip_eq] at a
      rw [lip_eq'] at b
      rw [lip_eq, lip_eq']
      have f1 := finiteLogNorm_le_mul_unipotent (I := I) hy n.2
      have f2 := fl_inv_le_fl_mul_inv (I := I) hy n.2
      constructor <;> linarith
    · have hkM : isBlockDiagonalFor I' k.2.val := (FundamentalDomainFolding.mem_adelicLevi.1 (Subgroup.mem_inf.1 hk).2).2.2
      have hQ : IsCompact (Prod.snd '' (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N : Set (AutomorphicRepresentationsGL.GA E (Fin N)))) := AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄.image continuous_snd
      have hkK : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N := (Subgroup.mem_inf.1 hk).1
      refine finiteConstantTerm_mul_mul_eq hII hkM hy hQ (fun m => ⟨k ^ m, pow_mem hkK m, rfl⟩) (fun m => ⟨k⁻¹ ^ m, pow_mem (inv_mem hkK) m, rfl⟩) fun z hz => ?_
      exact hL.finite_invariance k hk z hz
  · rw [hc t m]
    rfl
end C
end TwistedTraceFormula
end
end
