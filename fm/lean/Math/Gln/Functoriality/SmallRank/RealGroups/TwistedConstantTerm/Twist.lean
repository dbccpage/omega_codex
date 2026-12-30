import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.CompactConjugation
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def evL (δ : Type) [Fintype δ] [DecidableEq δ] : Mx N →ₗ[ℝ] CochainMatrix N δ where
  toFun := ev δ
  map_add' A B := by
    simp only [ev, coeffMap_add₂, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [ev, cf, realTraceInner_smul_right, RingHom.id_apply, Complex.ofReal_mul, Finset.smul_sum, mul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.coe_smul]
theorem ev_Y (i : ιP N) : ev δ (HermitianBasisMatrix₂ i) = e1 i := by
  simp only [ev, cf, ip_Yv_Yv_orthonormal]; simp
theorem kA_mul_ev {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) {V : Mx N} (hV : Vᴴ = V) : kA w g * ev δ V = ev δ (GroupConjMatrix g V) * kA w g := by
  have h0 : ∀ j, ev δ (GroupConjMatrix g (HermitianBasisMatrix₂ j)) = ∑ i, (((SymmetricComplexGL N).adp g i j : ℝ) : ℂ) • e1 i := fun j => by
    have e := map_sum (evL (N := N) δ) (fun i => (SymmetricComplexGL N).adp g i j • HermitianBasisMatrix₂ i) Finset.univ
    simp only [map_smul] at e
    rw [Cg_Y hg]
    refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Complex.coe_smul]
    exact congrArg _ (ev_Y i)
  have h1 : ∀ j, kA w g * e1 j = ev δ (GroupConjMatrix g (HermitianBasisMatrix₂ j)) * kA w g := fun j => by
    rw [ChainKernelIdentities.cochainAction_mul_wedge w hg, h0]
  have e2 : V = ∑ j, cf V j • HermitianBasisMatrix₂ j := (sum_ip_smul_Yv_of_hermitian hV).symm
  have e3 : ev δ V = ∑ j, cf V j • e1 j := by
    conv_lhs => rw [e2]
    have e := map_sum (evL (N := N) δ) (fun j => cf V j • HermitianBasisMatrix₂ j) Finset.univ
    simp only [map_smul] at e
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg _ (ev_Y j)
  have e4 : ev δ (GroupConjMatrix g V) = ∑ j, cf V j • ev δ (GroupConjMatrix g (HermitianBasisMatrix₂ j)) := by
    conv_lhs => rw [e2]
    have e := map_sum (evL (N := N) δ ∘ₗ CgL g) (fun j => cf V j • HermitianBasisMatrix₂ j) Finset.univ
    simp only [map_smul] at e
    exact e
  rw [e3, e4, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, h1]
theorem kA_mul_oK_dW {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (Z : Mx N) : kA w g * oK (w.dW (gZ Z)) = oK (w.dW (gZ (GroupConjMatrix g Z))) * kA w g := by
  simp only [kA, oK, ← mul_kronecker_mul, one_mul, mul_one, W_mul_dW]
theorem eW_eq_ev_mul_oK (i : ιP N) : eW w i = ev δ (HermitianBasisMatrix₂ i) * oK (w.dW (gZ (HermitianBasisMatrix₂ i))) := by
  rw [ev_Y, eW, e1, oK, ← mul_kronecker_mul, mul_one, one_mul]; rfl
def WedgeCoefficientSum : CochainMatrix N δ := ∑ i, eW w i
def fE : Mx N →ₗ[ℝ] Mx N →ₗ[ℝ] CochainMatrix N δ :=
  LinearMap.mk₂ ℝ (fun Y V => ev δ Y * oK (w.dW (gZ V)))
    (fun A B V => by rw [show ev δ (A + B) = ev δ A + ev δ B from map_add (evL δ) A B, add_mul])
    (fun c A V => by rw [show ev δ (c • A) = c • ev δ A from map_smul (evL δ) c A, smul_mul_assoc])
    (fun Y A B => by
      rw [show w.dW (gZ (A + B)) = w.dW (gZ A) + w.dW (gZ B) from map_add (dWRealLinear w) A B]
      simp only [oK, ← kr_apply₂, map_add, mul_add])
    (fun c Y A => by
      rw [show w.dW (gZ (c • A)) = c • w.dW (gZ A) from map_smul (dWRealLinear w) c A, ← mul_smul_comm]
      congr 1; ext p q; simp [oK, kroneckerMap_apply]; ring)
theorem kA_mul_Ew_comm {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : kA w g * WedgeCoefficientSum w = WedgeCoefficientSum w * kA w g := by
  have h : ∀ i, kA w g * eW w i = fE w (GroupConjMatrix g (HermitianBasisMatrix₂ i)) (GroupConjMatrix g (HermitianBasisMatrix₂ i)) * kA w g := fun i => by
    rw [eW_eq_ev_mul_oK, ← mul_assoc, kA_mul_ev w hg (hermitian_conjTranspose_Yv i), mul_assoc, kA_mul_oK_dW w hg, ← mul_assoc]; rfl
  rw [WedgeCoefficientSum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_mul, casimir_sum_groupConjMatrix_invariant (fE w) hg]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (eW_eq_ev_mul_oK w i).symm
def DqL : Mx N →ₗ[ℝ] CochainMatrix N δ where
  toFun := CompactActionDerivExtended w
  map_add' A B := by
    have e1 : bX (A + B) = bX A + bX B := map_add bXLinearMap A B
    have e2 : w.dW (gZ (A + B)) = w.dW (gZ A) + w.dW (gZ B) := map_add (dWRealLinear w) A B
    have e3 : (bX A + bX B).map Complex.ofReal = (bX A).map Complex.ofReal + (bX B).map Complex.ofReal := by
      ext; simp
    have e4 : (oK (w.dW (gZ A) + w.dW (gZ B)) : CochainMatrix N δ) = oK (w.dW (gZ A)) + oK (w.dW (gZ B)) := by
      ext p q; simp [oK, kroneckerMap_apply, mul_add]
    simp only [CompactActionDerivExtended, e1, e2, e3, e4, dLam_add, ← kl_ap, map_add]; abel
  map_smul' c A := by
    have e1 : bX (c • A) = c • bX A := map_smul bXLinearMap c A
    have e2 : w.dW (gZ (c • A)) = c • w.dW (gZ A) := map_smul (dWRealLinear w) c A
    have e3 : (c • bX A).map Complex.ofReal = (c : ℂ) • (bX A).map Complex.ofReal := by
      ext; simp
    simp only [CompactActionDerivExtended, e1, e2, e3, dLam_smul, RingHom.id_apply, smul_add]
    congr 1
    · ext p q; simp [kroneckerMap_apply]; ring
    · ext p q; simp [oK, kroneckerMap_apply]; ring
def fD (I : Finset ℕ) : Mx N →ₗ[ℝ] Mx N →ₗ[ℝ] CochainMatrix N δ :=
  LinearMap.mk₂ ℝ (fun Y V => CompactActionDerivExtended w (CompactPart I Y) * ev δ V)
    (fun A B V => by rw [Xo_map_add, show CompactActionDerivExtended w (CompactPart I A + CompactPart I B) = CompactActionDerivExtended w (CompactPart I A) + CompactActionDerivExtended w (CompactPart I B) from map_add (DqL w) _ _, add_mul])
    (fun c A V => by
      rw [show CompactPart I (c • A) = c • CompactPart I A from map_smul (XoL I) c A, show CompactActionDerivExtended w (c • CompactPart I A) = c • CompactActionDerivExtended w (CompactPart I A) from map_smul (DqL w) c _,
        smul_mul_assoc])
    (fun Y A B => by rw [show ev δ (A + B) = ev δ A + ev δ B from map_add (evL δ) A B, mul_add])
    (fun c Y A => by rw [show ev δ (c • A) = c • ev δ A from map_smul (evL δ) c A, mul_smul_comm])
theorem twistElement_mem_maximalCompact : AntidiagonalPermGL N ∈ (SymmetricComplexGL N).K := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (by
  have e : (AntidiagonalPermGL N).valᴴ = (AntidiagonalPermGL N).val := by
    have hJ : ∀ a b, (AntidiagonalPermGL N).val a b = (1 : Mx N) (Fin.revPerm a) b := fun a b => by
      have := congrFun (congrFun (ChainKernelIdentities.J_mul (1 : Mx N)) a) b
      rw [Matrix.mul_one] at this
      exact this
    ext a b
    rw [conjTranspose_apply, hJ, hJ, one_apply, one_apply]
    by_cases h : Fin.revPerm b = a
    · subst h; simp
    · have h2 : ¬ Fin.revPerm a = b := fun e => h (by rw [← e]; simp)
      have h' : ¬ b.rev = a := h
      have h2' : ¬ a.rev = b := h2
      simp [h', h2']
  rw [e, ← Units.val_mul, ChainKernelIdentities.twistElement_mul_self]; rfl)
def TwistedTraceOperator : CochainMatrix N δ := sI w * kA w (AntidiagonalPermGL N)
theorem sI_mul_ev_comm (V : Mx N) : sI w * ev δ V = ev δ V * sI w := by
  simp only [ev, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ChainKernelIdentities.sI_mul_e1_comm]
theorem sI_anticomm_wedgeCoefficientSum : sI w * WedgeCoefficientSum w = -(WedgeCoefficientSum w * sI w) := by
  simp only [WedgeCoefficientSum, Finset.mul_sum, Finset.sum_mul, ChainKernelIdentities.sI_mul_eW_anticomm, Finset.sum_neg_distrib]
theorem IJ_mul_ev {V : Mx N} (hV : Vᴴ = V) : TwistedTraceOperator w * ev δ V = ev δ (GroupConjMatrix (AntidiagonalPermGL N) V) * TwistedTraceOperator w := by
  rw [TwistedTraceOperator, mul_assoc, kA_mul_ev w twistElement_mem_maximalCompact hV, ← mul_assoc, sI_mul_ev_comm, mul_assoc]
theorem IJ_mul_Dq {X : Mx N} (h : Xᴴ = -X) : TwistedTraceOperator w * CompactActionDerivExtended w X = CompactActionDerivExtended w (GroupConjMatrix (AntidiagonalPermGL N) X) * TwistedTraceOperator w := by
  rw [TwistedTraceOperator, mul_assoc, kA_mul_Dq w twistElement_mem_maximalCompact h, ← mul_assoc, sI_mul_Dq_comm w (Cg_skew twistElement_mem_maximalCompact h), mul_assoc]
theorem IJ_mul_Ew_anticomm : TwistedTraceOperator w * WedgeCoefficientSum w = -(WedgeCoefficientSum w * TwistedTraceOperator w) := by
  rw [TwistedTraceOperator, mul_assoc, kA_mul_Ew_comm w twistElement_mem_maximalCompact, ← mul_assoc, sI_anticomm_wedgeCoefficientSum, neg_mul, mul_assoc]
theorem Cg_J_ap (V : Mx N) (a b : Fin N) : GroupConjMatrix (AntidiagonalPermGL N) V a b = V (Fin.rev a) (Fin.rev b) := by
  rw [GroupConjMatrix, ChainKernelIdentities.twistElement_inv, ChainKernelIdentities.mul_J, ChainKernelIdentities.J_mul]; simp
theorem blockIndex_rev {I : Finset ℕ} (hI : IsThetaStableBreakSet N I) (a : Fin N) : bk I (Fin.rev a) = I.card - bk I a := by
  have h1 : (I.filter (· ≤ ((Fin.rev a : Fin N) : ℕ))).card = (I.filter (fun i => ¬ i ≤ (a : ℕ))).card := by
    refine Finset.card_nbij' (fun i => N - i) (fun i => N - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.1 hi)
      have := hI.1 i hi'.1
      have h3 := hI.2 i hi'.1
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Fin.val_rev] at hi' ⊢
      have := a.2
      exact ⟨h3, by omega⟩
    · intro i hi
      have hi' := (Finset.mem_filter.1 hi)
      have := hI.1 i hi'.1
      have h3 := hI.2 i hi'.1
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Fin.val_rev] at hi' ⊢
      have := a.2
      exact ⟨h3, by omega⟩
    · intro i hi
      have := hI.1 i (Finset.mem_filter.1 hi).1
      simp only; omega
    · intro i hi
      have := hI.1 i (Finset.mem_filter.1 hi).1
      simp only; omega
  have h2 := Finset.card_filter_add_card_filter_not (s := I) (fun i => i ≤ (a : ℕ))
  simp only [bk]; omega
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
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
theorem bk_le_card₂ (I : Finset ℕ) (a : Fin N) : bk I a ≤ I.card := Finset.card_filter_le _ _
theorem bk_rev_lt_bk_rev_iff (hI : IsThetaStableBreakSet N I) (a b : Fin N) : bk I (Fin.rev a) < bk I (Fin.rev b) ↔ bk I b < bk I a := by
  have := bk_le_card₂ I a; have := bk_le_card₂ I b
  rw [blockIndex_rev hI, blockIndex_rev hI]; omega
theorem bk_rev_eq_bk_rev_iff (hI : IsThetaStableBreakSet N I) (a b : Fin N) : bk I (Fin.rev a) = bk I (Fin.rev b) ↔ bk I b = bk I a := by
  have := bk_le_card₂ I a; have := bk_le_card₂ I b
  rw [blockIndex_rev hI, blockIndex_rev hI]; omega
theorem Xo_Cg_JG (hI : IsThetaStableBreakSet N I) (V : Mx N) : CompactPart I (GroupConjMatrix (AntidiagonalPermGL N) V) = -GroupConjMatrix (AntidiagonalPermGL N) (CompactPart I V) := by
  ext a b
  simp only [CompactPart, strictBlockLowerPart, mU, Matrix.sub_apply, Matrix.neg_apply, of_apply, Cg_J_ap, bk_rev_lt_bk_rev_iff hI]
  split_ifs <;> simp
theorem mM_Cg_JG (hI : IsThetaStableBreakSet N I) (V : Mx N) : mM I (GroupConjMatrix (AntidiagonalPermGL N) V) = GroupConjMatrix (AntidiagonalPermGL N) (mM I V) := by
  ext a b
  simp only [mM, of_apply, Cg_J_ap, bk_rev_eq_bk_rev_iff hI, eq_comm (a := bk I b)]
def F2 (I : Finset ℕ) : CochainMatrix N δ := ∑ i, CompactDerivAlongBasis I w i * e1 i
def F1 (I : Finset ℕ) : CochainMatrix N δ := ∑ i, e1 i * CompactDerivAlongBasis I w i
theorem IJ_mul_F2_anticomm (hI : IsThetaStableBreakSet N I) : TwistedTraceOperator w * F2 w I = -(F2 w I * TwistedTraceOperator w) := by
  have h : ∀ i, TwistedTraceOperator w * (CompactDerivAlongBasis I w i * e1 i) = -(fD w I (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) * TwistedTraceOperator w) := fun i => by
    have sk := Xo_skewHermitian I (hermitian_conjTranspose_Yv i)
    rw [Dx_eq_Dq_Xo, ← ev_Y, ← mul_assoc, IJ_mul_Dq w sk, mul_assoc, IJ_mul_ev w (hermitian_conjTranspose_Yv i), ← mul_assoc]
    have e : fD w I (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) = CompactActionDerivExtended w (CompactPart I (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i))) * ev δ (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) := rfl
    rw [e, Xo_Cg_JG hI]
    have : CompactActionDerivExtended w (-GroupConjMatrix (AntidiagonalPermGL N) (CompactPart I (HermitianBasisMatrix₂ i))) = -CompactActionDerivExtended w (GroupConjMatrix (AntidiagonalPermGL N) (CompactPart I (HermitianBasisMatrix₂ i))) := map_neg (DqL w) _
    rw [this]; noncomm_ring
  have h2 : ∑ i, TwistedTraceOperator w * (CompactDerivAlongBasis I w i * e1 i) = ∑ i, -(fD w I (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) * TwistedTraceOperator w) :=
    Finset.sum_congr rfl fun i _ => h i
  have e : ∀ i, fD w I (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ i) = CompactDerivAlongBasis I w i * e1 i := fun i => by
    rw [Dx_eq_Dq_Xo, ← ev_Y]; rfl
  rw [F2, Finset.mul_sum, h2, Finset.sum_neg_distrib, ← Finset.sum_mul, casimir_sum_groupConjMatrix_invariant (fD w I) twistElement_mem_maximalCompact, Finset.sum_congr rfl fun i _ => e i]
def sg (I : Finset ℕ) (a b : Fin N) : ℝ := (if bk I b < bk I a then 1 else 0) - (if bk I a < bk I b then 1 else 0)
theorem Xo_apply (V : Mx N) (a b : Fin N) : CompactPart I V a b = (sg I a b : ℂ) * V a b := by
  simp only [CompactPart, strictBlockLowerPart, mU, sg, Matrix.sub_apply, of_apply]
  split_ifs <;> simp
theorem tr_h (i : ιP N) {H : Mx N} (hH : Hᴴ = H) : (HermitianBasisMatrix₂ i * H).trace = (ip (HermitianBasisMatrix₂ i) H : ℂ) := by
  have c : (starRingEnd ℂ) (HermitianBasisMatrix₂ i * H).trace = (HermitianBasisMatrix₂ i * H).trace := by
    have := trace_conjTranspose (HermitianBasisMatrix₂ i * H)
    rw [conjTranspose_mul, hH, hermitian_conjTranspose_Yv, trace_mul_comm] at this
    exact this.symm
  have im0 := Complex.conj_eq_iff_im.1 c
  rw [ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv i)]
  exact Complex.ext rfl (by simpa using im0)
theorem casimir_sum_trace_smul_Yv (A : Mx N) : ∑ i, (HermitianBasisMatrix₂ i * A).trace • HermitianBasisMatrix₂ i = A := by
  have h1 : ∀ H : Mx N, Hᴴ = H → ∑ i, (HermitianBasisMatrix₂ i * H).trace • HermitianBasisMatrix₂ i = H := fun H hH => by
    conv_rhs => rw [← sum_ip_smul_Yv_of_hermitian hH]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tr_h i hH, Complex.coe_smul]
  set H1 : Mx N := (2⁻¹ : ℂ) • (A + Aᴴ)
  set H2 : Mx N := ((2⁻¹ : ℂ) * -Complex.I) • (A - Aᴴ)
  have e1 : H1ᴴ = H1 := by simp [H1, conjTranspose_smul, add_comm]
  have e2 : H2ᴴ = H2 := by
    simp only [H2, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext a b; simp [Matrix.smul_apply, Matrix.sub_apply]; ring
  have e : A = H1 + Complex.I • H2 := by
    ext a b
    simp only [H1, H2, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf; simp; ring
  conv_rhs => rw [e, ← h1 H1 e1, ← h1 H2 e2]
  conv_lhs => rw [e]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, add_smul, smul_smul, smul_eq_mul]
theorem casimir_sum_Yv_entry_mul_entry (a b c e : Fin N) : ∑ i, HermitianBasisMatrix₂ i a b * HermitianBasisMatrix₂ i c e = if a = e ∧ b = c then 1 else 0 := by
  have h := congrFun (congrFun (casimir_sum_trace_smul_Yv (single b a (1 : ℂ))) c) e
  have t : ∀ i, (HermitianBasisMatrix₂ i * single b a (1 : ℂ)).trace = HermitianBasisMatrix₂ i a b := fun i => by
    rw [trace_mul_comm]
    simp [trace, diag, single_apply, mul_apply, ite_and]
  simp only [Matrix.sum_apply, Matrix.smul_apply, t, smul_eq_mul] at h
  rw [h, single_apply]
  by_cases h1 : a = e <;> by_cases h2 : b = c <;> simp [h1, h2, eq_comm]
def vd (I : Finset ℕ) (a : Fin N) : ℝ := 2 * ∑ b, sg I a b
def vv (I : Finset ℕ) : Mx N := ∑ i, (CompactPart I (HermitianBasisMatrix₂ i) * HermitianBasisMatrix₂ i - HermitianBasisMatrix₂ i * CompactPart I (HermitianBasisMatrix₂ i))
theorem sg_antisymm (a b : Fin N) : sg I b a = -sg I a b := by simp only [sg]; ring
theorem vv_eq_xiM : vv I = xiM (vd I : Fin N → ℝ) := by
  ext a c
  simp only [vv, Matrix.sum_apply, Matrix.sub_apply, mul_apply, Xo_apply]
  have e : ∀ i, (∑ b, (sg I a b : ℂ) * HermitianBasisMatrix₂ i a b * HermitianBasisMatrix₂ i b c) - ∑ b, HermitianBasisMatrix₂ i a b * ((sg I b c : ℂ) * HermitianBasisMatrix₂ i b c) =
      ∑ b, ((sg I a b : ℂ) - sg I b c) * (HermitianBasisMatrix₂ i a b * HermitianBasisMatrix₂ i b c) := fun i => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, casimir_sum_Yv_entry_mul_entry]
  by_cases h : a = c
  · subst h
    simp only [xiM, diagonal_apply_eq, vd, true_and, and_true, if_true, mul_one, sg_antisymm a]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_congr rfl]
    intro b _
    simp [sg_antisymm a b]; ring
  · simp [h, xiM, diagonal_apply_ne _ h]
def tau (I : Finset ℕ) (V : Mx N) : ℝ := -ip V (vv I)
theorem tau_eq {V : Mx N} (hV : Vᴴ = V) : tau I V = 2 * ∑ p : Pn N I, ((V p.1.1 p.1.1).re - (V p.1.2 p.1.2).re) := by
  have e1 : ip V (vv I) = ∑ a, vd I a * (V a a).re := by
    rw [ip_eq_re_trace_of_hermitian hV, vv_eq_xiM, trace]
    simp only [diag, xiM, mul_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  have e2 : ∑ p : Pn N I, ((V p.1.1 p.1.1).re - (V p.1.2 p.1.2).re) =
      ∑ a : Fin N, ∑ b : Fin N, if bk I a < bk I b then (V a a).re - (V b b).re else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N => bk I p.1 < bk I p.2) (by simp)
      (fun p => (V p.1 p.1).re - (V p.2 p.2).re), Finset.sum_filter, Fintype.sum_prod_type]
  have e3 : ∑ a : Fin N, ∑ b : Fin N, (if bk I a < bk I b then (V b b).re else 0) = ∑ a : Fin N, ∑ b : Fin N, (if bk I b < bk I a then (V a a).re else 0) :=
    Finset.sum_comm
  have e4 : ∑ a : Fin N, ∑ b : Fin N, (if bk I a < bk I b then (V a a).re - (V b b).re else 0) =
      ∑ a : Fin N, ∑ b : Fin N, (if bk I a < bk I b then (V a a).re else 0) - ∑ a : Fin N, ∑ b : Fin N, (if bk I a < bk I b then (V b b).re else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [tau, e1, e2, e4, e3, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, vd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sg]
  split_ifs <;> ring
theorem F2_sub_F1_eq_ev : F2 w I - F1 w I = ev δ (vv I) := by
  have h : ∀ i, CompactDerivAlongBasis I w i * e1 i - e1 i * CompactDerivAlongBasis I w i = ∑ l, ((bi I i l i : ℝ) : ℂ) • e1 l := fun i => by
    rw [Dx_eq_kronecker_add_oK, add_mul, mul_add, oK, e1]
    simp only [← mul_kronecker_mul, mul_one, one_mul]
    rw [add_sub_add_comm, sub_self, add_zero, ← kl_ap, ← kl_ap, ← map_sub, dLam_eps, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [kl_ap, smul_kronecker]; rfl
  rw [F2, F1, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm, ev]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [cf, vv, realTraceInner_sum_right]
  push_cast
  rfl
theorem Cg_JG_vv_eq_neg (hI : IsThetaStableBreakSet N I) : GroupConjMatrix (AntidiagonalPermGL N) (vv I) = -vv I := by
  have s : ∀ a b : Fin N, sg I (Fin.rev a) (Fin.rev b) = -sg I a b := fun a b => by
    simp only [sg, bk_rev_lt_bk_rev_iff hI]; ring
  have v : ∀ a : Fin N, vd I (Fin.rev a) = -vd I a := fun a => by
    simp only [vd]
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, s, Finset.sum_neg_distrib]; ring
  rw [vv_eq_xiM]
  ext a b
  rw [Cg_J_ap]
  by_cases h : a = b
  · subst h; simp [xiM, v]
  · have : Fin.rev a ≠ Fin.rev b := fun e => h (Fin.rev_injective e)
    simp [xiM, diagonal_apply_ne _ h, diagonal_apply_ne _ this]
theorem vv_hermitian : (vv I : Mx N)ᴴ = vv I := by rw [vv_eq_xiM]; exact xiM_conjTranspose _
def RightZeroOrderTerm (I : Finset ℕ) : CochainMatrix N δ := ∑ i, (-(tau I (HermitianBasisMatrix₂ i) : ℂ) • e1 i - CompactDerivAlongBasis I w i * e1 i + eW w i)
theorem CL_eq_neg_F1_add : LeftZeroOrderTerm I w = -F1 w I + WedgeCoefficientSum w := by
  simp only [LeftZeroOrderTerm, F1, WedgeCoefficientSum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
theorem CR_eq_ev_sub_F2_add_Ew : RightZeroOrderTerm w I = ev δ (vv I) - F2 w I + WedgeCoefficientSum w := by
  have : ∑ i, (-(tau I (HermitianBasisMatrix₂ i) : ℂ) • (e1 i : CochainMatrix N δ)) = ev δ (vv I : Mx N) := by
    simp only [ev, cf, tau, realTraceInner_comm (HermitianBasisMatrix₂ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  simp only [RightZeroOrderTerm, F2, WedgeCoefficientSum, Finset.sum_add_distrib, Finset.sum_sub_distrib, this]
theorem zero_ord (hI : IsThetaStableBreakSet N I) : TwistedTraceOperator w * LeftZeroOrderTerm I w + RightZeroOrderTerm w I * TwistedTraceOperator w = 0 := by
  have a := IJ_mul_ev w (vv_hermitian (I := I))
  rw [Cg_JG_vv_eq_neg hI, show ev δ (-vv I) = -ev δ (vv I) from map_neg (evL δ) _] at a
  have b := IJ_mul_F2_anticomm w hI
  have c := IJ_mul_Ew_anticomm w
  have e := F2_sub_F1_eq_ev w (I := I)
  have f1 : F1 w I = F2 w I - ev δ (vv I) := by rw [← e]; abel
  rw [CL_eq_neg_F1_add, CR_eq_ev_sub_F2_add_Ew, f1]
  simp only [mul_add, add_mul, sub_mul, mul_neg, mul_sub, a, b, c, neg_mul]
  abel
theorem tr_zero (hI : IsThetaStableBreakSet N I) (B : CochainMatrix N δ) : (TwistedTraceOperator w * (LeftZeroOrderTerm I w * B)).trace + (TwistedTraceOperator w * (B * RightZeroOrderTerm w I)).trace = 0 := by
  have : (TwistedTraceOperator w * (B * RightZeroOrderTerm w I)).trace = (RightZeroOrderTerm w I * TwistedTraceOperator w * B).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
  rw [this, ← mul_assoc, ← trace_add, ← add_mul, zero_ord w hI]; simp
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
