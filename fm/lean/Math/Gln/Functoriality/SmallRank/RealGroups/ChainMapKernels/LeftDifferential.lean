import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerData
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.GelfandInvariantAction₂
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem coe_sum' {J : Type} (s : Finset J) (f : J → SmoothCompactKernels N δ) (x) : (∑ j ∈ s, f j).1 x = ∑ j ∈ s, (f j).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih => simp only [Finset.sum_insert hj]; rw [← ih]; rfl
def Lop : RR (SmoothCompactKernels N δ) := ∑ i, (-(mL (e1 i) * dLo ((SymmetricComplexGL N).Y i)) + mL (eW w i))
theorem Lop_ap (k : SmoothCompactKernels N δ) (x) : (Lop w k).1 x = ∑ i, (-(e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k.1 x) + eW w i * k.1 x) := by
  simp only [Lop, LinearMap.sum_apply, coe_sum']
  rfl
theorem oK_dW_mul_e1_eq_eW (i) : oK (w.dW ((SymmetricComplexGL N).Y i)) * e1 i = eW w i := by
  simp only [oK, e1, eW, ← mul_kronecker_mul, one_mul, mul_one]
abbrev dd (k : SmoothCompactKernels N δ) : SmoothCompactKernels N δ := ceDifferential (GeneralLinearCartanBasis N) (th w) eE k
theorem kernelDifferential_apply (k : SmoothCompactKernels N δ) (x) : (dd w k).1 x = ∑ i, (dRm ((SymmetricComplexGL N).Y i) k.1 x * e1 i - k.1 x * eW w i) := by
  simp only [dd, ceDifferential, coe_sum']
  refine Finset.sum_congr rfl fun i _ => ?_
  show (dRm ((SymmetricComplexGL N).Y i) k.1 x + k.1 x * -oK (w.dW ((SymmetricComplexGL N).Y i))) * e1 i = _
  rw [add_mul, mul_neg, neg_mul, Matrix.mul_assoc, oK_dW_mul_e1_eq_eW, ← sub_eq_add_neg]
theorem dK1 (k : SmoothCompactKernels N δ) (x) : dK w 1 k.1 x = (Lop w k - dd w k).1 x := by
  show _ = (Lop w k).1 x - (dd w k).1 x
  rw [Lop_ap, kernelDifferential_apply, dK, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pow_one, neg_smul, one_smul]; abel
theorem dK0 (k : SmoothCompactKernels N δ) (x) : dK w 0 k.1 x = (Lop w k + dd w k).1 x := by
  show _ = (Lop w k).1 x + (dd w k).1 x
  rw [Lop_ap, kernelDifferential_apply, dK, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pow_zero, one_smul]; abel
def CommutesWithRightAction (T : RR (SmoothCompactKernels N δ)) : Prop := (∀ Z, Lo Z * T = T * Lo Z) ∧ ∀ Z, ColumnIndexAction w Z * T = T * ColumnIndexAction w Z
theorem commutesWithRightAction_kernelMulLeft (M : CochainMatrix N δ) : CommutesWithRightAction w (mL M) := ⟨fun Z => rightDerivEnd_commute_mL _ _, fun Z => (mL_commute_mR _ _).symm⟩
theorem commutesWithRightAction_kernelMulRight_kronecker (A : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) : CommutesWithRightAction w (mR (A ⊗ₖ (1 : Matrix δ δ ℂ))) :=
  ⟨fun Z => hLm _ _, fun Z => hQe w _ _⟩
theorem commutesWithRightAction_kernelLeftTranslate (g : GC N) : CommutesWithRightAction w (kernelLeftTranslation g : RR (SmoothCompactKernels N δ)) := ⟨fun Z => (tL_commute_rightDerivEnd _ _).symm, fun Z => (tL_commute_mR _ _).symm⟩
theorem kernelEnd_mul_neg (T U : RR (SmoothCompactKernels N δ)) : T * -U = -(T * U) := LinearMap.ext fun k => map_neg T (U k)
theorem kernelEnd_neg_mul (T U : RR (SmoothCompactKernels N δ)) : -U * T = -(U * T) := rfl
theorem cm_Lop : CommutesWithRightAction w (Lop w) := by
  have a : ∀ Z : ComplexSquareMatrix₂ (Fin N), ∀ i, Lo Z * (mL (e1 i) * dLo ((SymmetricComplexGL N).Y i)) = (mL (e1 i) * dLo ((SymmetricComplexGL N).Y i)) * (Lo Z : RR (SmoothCompactKernels N δ)) := fun Z i => by
    rw [← mul_assoc, Lo_ap, rightDerivEnd_commute_mL, mul_assoc, ← leftDeriv_mul_rightDerivEnd_comm, mul_assoc]
  have b : ∀ M : CochainMatrix N δ, ∀ i, mR M * (mL (e1 i) * dLo ((SymmetricComplexGL N).Y i)) = (mL (e1 i) * dLo ((SymmetricComplexGL N).Y i)) * mR M := fun M i => by
    rw [← mul_assoc, ← mL_commute_mR, mul_assoc, mul_assoc, dLo_commute_mR]
  constructor
  · intro Z
    simp only [Lop, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, add_mul, kernelEnd_mul_neg, kernelEnd_neg_mul, a, Lo_ap, rightDerivEnd_commute_mL]
  · intro Z
    simp only [Lop, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, add_mul, kernelEnd_mul_neg, kernelEnd_neg_mul, Qo_eq_mR_neg_oK, b, mL_commute_mR]
abbrev hK (h : Bool) (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ)) : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ) := hF (M := RR (SmoothCompactKernels N δ)) h F
theorem hF_cm {F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ)} {T : RR (SmoothCompactKernels N δ)} (h : Bool) (hF' : ∀ Z, F Z * T = T * F Z) (Z) :
    hK h F Z * T = T * hK h F Z := by
  cases h
  · exact hF' _
  · exact hF' _
structure IsRightActionSplitting (h : Bool) (Lp Qp : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ)) : Prop where
  sum : ∀ Z, hK h (th w) Z = Lp Z + Qp Z
  lL : LiePreservesCommutator Lp
  lQ : LiePreservesCommutator Qp
  lq : ∀ Z W, Lp Z * Qp W = Qp W * Lp Z
  cL : ∀ T, CommutesWithRightAction w T → ∀ Z, Lp Z * T = T * Lp Z
  cQ : ∀ T, CommutesWithRightAction w T → ∀ Z, Qp Z * T = T * Qp Z
theorem hF_lq {F G : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ)} (h : Bool) (hc : ∀ Z W, F Z * G W = G W * F Z) (Z W) :
    hK h F Z * hK h G W = hK h G W * hK h F Z := by
  cases h
  · exact hc _ _
  · exact hc _ _
theorem isRightActionSplitting_Lo_columnIndexAction (h : Bool) : IsRightActionSplitting w h (hK h Lo) (hK h (ColumnIndexAction w)) where
  sum Z := hF_add (θ := th w) (Lo := Lo) (Qo := ColumnIndexAction w) (fun Z => th_eq w Z) h Z
  lL := hF_lie lieO_Lo h
  lQ := hF_lie (lieO_columnIndexAction w) h
  lq := hF_lq h (hLQ w)
  cL T hT := hF_cm h hT.1
  cQ T hT := hF_cm h hT.2
theorem isRightActionSplitting_columnIndexAction_Lo (h : Bool) : IsRightActionSplitting w h (hK h (ColumnIndexAction w)) (hK h Lo) where
  sum Z := by rw [add_comm]; exact hF_add (θ := th w) (Lo := Lo) (Qo := ColumnIndexAction w) (fun Z => th_eq w Z) h Z
  lL := hF_lie (lieO_columnIndexAction w) h
  lQ := hF_lie lieO_Lo h
  lq Z W := (hF_lq h (hLQ w) W Z).symm
  cL T hT := hF_cm h hT.2
  cQ T hT := hF_cm h hT.1
def ExteriorDegreeMatrix (N : ℕ) : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ := diagonal fun S => (S.card : ℂ)
theorem kD (M : CochainMatrix N δ) (P Q : CochainIndex N δ) : (M * (ExteriorDegreeMatrix N ⊗ₖ (1 : Matrix δ δ ℂ))) P Q = M P Q * (Q.1.card : ℂ) := by
  simp only [mul_apply, kroneckerMap_apply, ExteriorDegreeMatrix, diagonal_apply, one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single Q.1, Finset.sum_eq_single Q.2]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp
theorem Dg_kronecker_one_mul_apply (M : CochainMatrix N δ) (P Q : CochainIndex N δ) : ((ExteriorDegreeMatrix N ⊗ₖ (1 : Matrix δ δ ℂ)) * M) P Q = (P.1.card : ℂ) * M P Q := by
  simp only [mul_apply, kroneckerMap_apply, ExteriorDegreeMatrix, diagonal_apply, one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single P.1, Finset.sum_eq_single P.2]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem deg0_iff (k : SmoothCompactKernels N δ) : Deg0 k.1 ↔ mR (ExteriorDegreeMatrix N ⊗ₖ (1 : Matrix δ δ ℂ)) k = mL (ExteriorDegreeMatrix N ⊗ₖ (1 : Matrix δ δ ℂ)) k := by
  constructor
  · intro h
    refine smoothCompactKernels_ext fun x => Matrix.ext fun P Q => ?_
    rw [kernelMulRight_apply, kernelMulLeft_apply, kD, Dg_kronecker_one_mul_apply]
    by_cases e : k.1 x P Q = 0
    · simp [e]
    · rw [h x P Q e, mul_comm]
  · intro h x P Q e
    have := congrFun (congrFun (congrFun (congrArg Subtype.val h) x) P) Q
    have t : k.1 x P Q * (Q.1.card : ℂ) = (P.1.card : ℂ) * k.1 x P Q := by
      rw [← kD, ← Dg_kronecker_one_mul_apply]; exact this
    have t' : (Q.1.card : ℂ) = (P.1.card : ℂ) := mul_left_cancel₀ e (t.trans (mul_comm _ _))
    exact_mod_cast t'
end TwistedTraceFormula.GelfandInvariantAction₂
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.GelfandInvariantAction₂
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
structure Ce (h : Bool) (Zc : RR (SmoothCompactKernels N δ)) : Prop where
  cm : ∀ T, CommutesWithRightAction w T → Zc * T = T * Zc
  th : ∀ Z, Zc * hK h (th w) Z = hK h (th w) Z * Zc
variable {w} {h : Bool} {Lp Qp : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ)} {Zc : RR (SmoothCompactKernels N δ)}
theorem ce_trace_LL_pow (P : IsRightActionSplitting w h Lp Qp) (m : ℕ) : Ce w h (LL Lp ^ m).trace :=
  ⟨fun T hT => trace_LL_pow_commute (P.cL T hT) m, fun Z => trace_LL_pow_commute_theta P.sum P.lL P.lq m Z⟩
theorem ce_trace_QQ_pow (P : IsRightActionSplitting w h Lp Qp) (m : ℕ) : Ce w h (NegTransposeHolomorphicMatrix Qp ^ m).trace :=
  ⟨fun T hT => trace_QQ_pow_commute (P.cQ T hT) m, fun Z => trace_QQ_pow_commute_theta P.sum P.lQ P.lq m Z⟩
theorem isCentralKernelOperator_smul (c : ℂ) (hc : Ce w h Zc) : Ce w h (c • Zc) :=
  ⟨fun T hT => by rw [smul_mul_assoc, hc.cm T hT, mul_smul_comm], fun Z => by rw [smul_mul_assoc, hc.th Z, mul_smul_comm]⟩
variable (w) in
theorem cm_lam (a) : CommutesWithRightAction w (lam (GeneralLinearCartanBasis N) (eE (N := N) (δ := δ)) eI a) := by
  rw [lam_eq, ← neg_kronecker_left]; exact commutesWithRightAction_kernelMulRight_kronecker w _
variable (w) in
theorem cm_E (i) : CommutesWithRightAction w (eE (N := N) (δ := δ) i) := commutesWithRightAction_kernelMulRight_kronecker w _
variable (w) in
theorem cm_I (i) : CommutesWithRightAction w (eI (N := N) (δ := δ) i) := commutesWithRightAction_kernelMulRight_kronecker w _
theorem ap_c {T : RR (SmoothCompactKernels N δ)} (e : Zc * T = T * Zc) (a : SmoothCompactKernels N δ) : Zc (T a) = T (Zc a) :=
  LinearMap.congr_fun e a
theorem inv_c (hc : Ce w h Zc) {a : SmoothCompactKernels N δ} (ha : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI a) : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI (Zc a) := by
  rw [← inv_h h] at ha ⊢
  intro b
  have := ha b
  rw [lam_h] at this ⊢
  rw [← ap_c (hc.th _), ← ap_c (hc.cm _ (cm_lam w b)), ← map_add, this, map_zero]
theorem kernelDifferential_comm_of_ce (hc : Ce w h Zc) (a : SmoothCompactKernels N δ) : dd w (Zc a) = Zc (dd w a) := by
  simp only [dd, ← ceDifferential_hB_hF (B := GeneralLinearCartanBasis N) (θ := th w) (E := eE) h]
  simp only [ceDifferential, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ap_c (hc.th _), ap_c (hc.cm _ (cm_E w i))]
theorem eqL_T (a : SmoothCompactKernels N δ) (hL : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, a.1 (g * x) = kA w g * a.1 x) (g) (hg : g ∈ (SymmetricComplexGL N).K) :
    kernelLeftTranslation g a = mL (kA w g) a := smoothCompactKernels_ext fun x => hL g hg x
theorem eqL_of (b : SmoothCompactKernels N δ) (h : ∀ g ∈ (SymmetricComplexGL N).K, kernelLeftTranslation g b = mL (kA w g) b) (g) (hg : g ∈ (SymmetricComplexGL N).K) (x) :
    b.1 (g * x) = kA w g * b.1 x := congrFun (congrArg Subtype.val (h g hg)) x
theorem chain_a {a : SmoothCompactKernels N δ} (ha : Chain w a.1) : Lop w a + dd w a = 0 :=
  smoothCompactKernels_ext fun x => ((dK0 w a x).symm.trans (ha.2.2 x))
theorem chain_c (hc : Ce w h Zc) {a : SmoothCompactKernels N δ} (ha : Chain w a.1) : Chain w (Zc a).1 := by
  have hI := inv_of_eqR w a ha.1.eqR
  refine ⟨⟨(Zc a).2.1, (Zc a).2.2, eqL_of _ fun g hg => ?_, eqR_of_inv w _ (inv_c hc hI)⟩, ?_, fun x => ?_⟩
  · rw [← ap_c (hc.cm _ (commutesWithRightAction_kernelLeftTranslate w g)), eqL_T a ha.1.eqL g hg, ap_c (hc.cm _ (commutesWithRightAction_kernelMulLeft w _))]
  · rw [deg0_iff, ← ap_c (hc.cm _ (commutesWithRightAction_kernelMulRight_kronecker w _)), (deg0_iff a).1 ha.2.1, ap_c (hc.cm _ (commutesWithRightAction_kernelMulLeft w _))]
  · rw [dK0, kernelDifferential_comm_of_ce hc, ← ap_c (hc.cm _ (cm_Lop w)), ← map_add, chain_a ha, map_zero]; rfl
theorem kernelMulRight_mul_Lop_comm (M : CochainMatrix N δ) : mR M * Lop w = Lop w * mR M := by
  have b : ∀ i, mR M * (mL (e1 i) * dLo ((SymmetricComplexGL N).Y i)) = (mL (e1 i) * dLo ((SymmetricComplexGL N).Y i)) * mR M := fun i => by
    rw [← mul_assoc, ← mL_commute_mR, mul_assoc, mul_assoc, dLo_commute_mR]
  simp only [Lop, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_mul, kernelEnd_mul_neg, kernelEnd_neg_mul, b, mL_commute_mR]
theorem eps_transpose_mul_exteriorDegreeMatrix (i : Sy.ιP N) : (eps ℂ i)ᵀ * ExteriorDegreeMatrix N = ExteriorDegreeMatrix N * (eps ℂ i)ᵀ + (eps ℂ i)ᵀ := by
  have := ExteriorMultiplicationMatrices.dLam_eps' (1 : Matrix (Sy.ιP N) (Sy.ιP N) ℂ) i
  rw [ExteriorMultiplicationMatrices.dLam_one'] at this
  have e : ∑ j, (1 : Matrix (Sy.ιP N) (Sy.ιP N) ℂ) j i • eps ℂ j = eps ℂ i := by simp [one_apply]
  rw [e] at this
  have t := congrArg transpose this
  simp only [transpose_sub, transpose_mul, diagonal_transpose] at t
  exact sub_eq_iff_eq_add'.1 t
theorem Gc_I (i : Sy.ιP N) : mR (ExteriorDegreeMatrix N ⊗ₖ (1 : Matrix δ δ ℂ)) * eI i = eI i * mR (ExteriorDegreeMatrix N ⊗ₖ (1 : Matrix δ δ ℂ)) + eI i := by
  simp only [eI, mR_mul_mR, kronecker_one_mul_kronecker_one, eps_transpose_mul_exteriorDegreeMatrix, add_kronecker, mR_map_add]
variable (w) in
theorem wigner_homotopy_of_chain (P : IsRightActionSplitting w h Lp Qp) (m : ℕ) {a : SmoothCompactKernels N δ} (ha : Chain w a.1) :
    Ker w (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m a).1 ∧ LowersDegreeByOne (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m a).1 ∧
    (LL Lp ^ m).trace a - (NegTransposeHolomorphicMatrix Qp ^ m).trace a = -(Lop w (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m a) - dd w (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m a)) := by
  have hI := inv_of_eqR w a ha.1.eqR
  have hI' := (inv_h h a).2 hI
  have cE := fun Z i => P.cL _ (cm_E w i) Z
  have cE' := fun Z i => P.cQ _ (cm_E w i) Z
  have cI := fun Z i => P.cL _ (cm_I w i) Z
  have cI' := fun Z i => P.cQ _ (cm_I w i) Z
  have hHT : ∀ T : RR (SmoothCompactKernels N δ), CommutesWithRightAction w T → (∀ M, mR M * T = T * mR M) → ∀ c, WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m (T c) = T (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m c) :=
    fun T hT hM c => HC_T (P.cL T hT) (P.cQ T hT) (fun i => hM _) m c
  refine ⟨⟨(WignerHomotopyOperator _ _ _ _ _ a).2.1, (WignerHomotopyOperator _ _ _ _ _ a).2.2, eqL_of _ fun g hg => ?_, eqR_of_inv w _ ?_⟩, ?_, ?_⟩
  · rw [← hHT _ (commutesWithRightAction_kernelLeftTranslate w g) (fun M => (tL_commute_mR g M).symm), eqL_T a ha.1.eqL g hg, hHT _ (commutesWithRightAction_kernelMulLeft w _) (fun M => (mL_commute_mR _ M).symm)]
  · refine (inv_h h _).1 (HC_inv car P.sum P.lL P.lQ P.lq cI cI' ?_ ?_ hI' m)
    · intro Z b; rw [lam_h]; exact P.cL _ (cm_lam w b) Z
    · intro Z b; rw [lam_h]; exact P.cQ _ (cm_lam w b) Z
  · have g1 := HC_G (B := hB h (GeneralLinearCartanBasis N)) (P.cL _ (commutesWithRightAction_kernelMulRight_kronecker w (ExteriorDegreeMatrix N))) (P.cQ _ (commutesWithRightAction_kernelMulRight_kronecker w (ExteriorDegreeMatrix N))) Gc_I m a
    rw [(deg0_iff a).1 ha.2.1, hHT _ (commutesWithRightAction_kernelMulLeft w _) (fun M => (mL_commute_mR _ M).symm)] at g1
    intro x Q R hne
    have e := congrFun (congrFun (congrFun (congrArg Subtype.val g1) x) Q) R
    have e' : (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m a).1 x Q R * (R.1.card : ℂ) =
        (Q.1.card : ℂ) * (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m a).1 x Q R + (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) Lp Qp eI m a).1 x Q R := by
      rw [← kD, ← Dg_kronecker_one_mul_apply]; exact e
    have : (R.1.card : ℂ) = (Q.1.card : ℂ) + 1 := mul_left_cancel₀ hne (by rw [e']; ring)
    exact_mod_cast this
  · have W := wigner_homotopy_identity (B := hB h (GeneralLinearCartanBasis N)) (θ := hK h (th w)) (E := eE) (I := eI) car P.sum P.lL P.lQ P.lq cE cE' cI cI' hI' m
    rw [W, ceDifferential_hB_hF, ceDifferential_hB_hF]
    have : dd w a = -Lop w a := eq_neg_of_add_eq_zero_right (chain_a ha)
    rw [show ceDifferential (GeneralLinearCartanBasis N) (th w) eE a = dd w a from rfl, this, HC_neg, hHT _ (cm_Lop w) (fun M => kernelMulRight_mul_Lop_comm M)]
    abel
end TwistedTraceFormula.GelfandInvariantAction₂
end
end
