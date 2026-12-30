import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerHomotopy
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CochainInvariance
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.GelfandInvariantAction₂
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
abbrev gZ (Z : ComplexSquareMatrix₂ (Fin N)) : (SymmetricComplexGL N).g := ⟨Z, Submodule.mem_top⟩
abbrev GeneralLinearCartanBasis (N : ℕ) := UnitaryBaseChange.Wt.generalLinearCartanBases N
theorem entrywiseRightDeriv_commutator {X Y : Type} [Fintype X] [Fintype Y] {k : GC N → Matrix X Y ℂ} (h : SmK k) (Z A : ComplexSquareMatrix₂ (Fin N)) (x) :
    dRm (gZ (Z * A - A * Z)) k x = dRm (gZ Z) (dRm (gZ A) k) x - dRm (gZ A) (dRm (gZ Z) k) x := Matrix.ext fun P Q => by
  have := (smE h P Q).dR_commutator (I := Unit) (Z := gZ Z) (Z' := gZ A) (c := fun _ => 1) (W := fun _ => gZ (Z * A - A * Z)) (by simp) x
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at this
  exact this.symm
theorem exists_clm_rightDeriv_eq (φ : GC N → ℂ) (h : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (x) : ∃ T : ComplexSquareMatrix₂ (Fin N) →L[ℝ] ℂ, ∀ Z : ComplexSquareMatrix₂ (Fin N),
    rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ Z) φ x = T (((SymmetricComplexGL N).r x) * Z) := by
  obtain ⟨T, _, _, h2⟩ := h.exT x
  exact ⟨T, fun Z => h2 _⟩
def Lo : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ) where
  toFun Z := rightDerivEnd (gZ Z)
  map_add' Z Z' := LinearMap.ext fun k => smoothCompactKernels_ext fun x => Matrix.ext fun P Q => by
    obtain ⟨T, h⟩ := exists_clm_rightDeriv_eq _ (smE k.2.1 P Q) x
    show rightLieDerivative₂ _ (gZ (Z + Z')) (fun y => k.1 y P Q) x = rightLieDerivative₂ _ (gZ Z) (fun y => k.1 y P Q) x + rightLieDerivative₂ _ (gZ Z') (fun y => k.1 y P Q) x
    rw [h, h, h, mul_add, map_add]
  map_smul' r Z := by
    rw [RingHom.id_apply, ← Complex.coe_smul r (rightDerivEnd (gZ Z))]
    refine LinearMap.ext fun k => smoothCompactKernels_ext fun x => Matrix.ext fun P Q => ?_
    obtain ⟨T, h⟩ := exists_clm_rightDeriv_eq _ (smE k.2.1 P Q) x
    show rightLieDerivative₂ _ (gZ (r • Z)) (fun y => k.1 y P Q) x = (r : ℂ) * rightLieDerivative₂ _ (gZ Z) (fun y => k.1 y P Q) x
    rw [h, h, mul_smul_comm, map_smul, Complex.real_smul]
theorem Lo_ap (Z) : (Lo Z : RR (SmoothCompactKernels N δ)) = rightDerivEnd (gZ Z) := rfl
theorem lieO_Lo : LiePreservesCommutator (Lo (N := N) (δ := δ)) := fun Z A => LinearMap.ext fun k => smoothCompactKernels_ext fun x => by
  exact entrywiseRightDeriv_commutator k.2.1 Z A x
theorem exists_clm_dW_apply (a b : δ) : ∃ T : ComplexSquareMatrix₂ (Fin N) →L[ℝ] ℂ, ∀ Z : ComplexSquareMatrix₂ (Fin N), w.dW (gZ Z) a b = T Z := by
  obtain ⟨T, h⟩ := exists_clm_rightDeriv_eq (fun x => w.W x a b) (w.sm a b) 1
  refine ⟨T, fun Z => ?_⟩
  have e := h Z
  simp only [rightLieDerivative₂, one_mul, map_one] at e
  rw [← e]; exact (w.hasDerivAtCoefficient _ a b).deriv.symm
def dWRealLinear : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] Matrix δ δ ℂ where
  toFun Z := w.dW (gZ Z)
  map_add' Z Z' := Matrix.ext fun a b => by
    obtain ⟨T, h⟩ := exists_clm_dW_apply w a b
    simp only [Matrix.add_apply, h, map_add]
  map_smul' r Z := Matrix.ext fun a b => by
    obtain ⟨T, h⟩ := exists_clm_dW_apply w a b
    simp only [Matrix.smul_apply, h, map_smul, RingHom.id_apply]
theorem dW_commutator (Z A : ComplexSquareMatrix₂ (Fin N)) : w.dW (gZ (Z * A - A * Z)) = w.dW (gZ Z) * w.dW (gZ A) - w.dW (gZ A) * w.dW (gZ Z) := by
  have sm : SmK (fun x => w.W x) := fun P Q x => w.sm P Q x
  have e : ∀ (Z : ComplexSquareMatrix₂ (Fin N)) x, dRm (gZ Z) (fun x => w.W x) x = w.W x * w.dW (gZ Z) := fun Z x =>
    dRm_eq fun P Q => W_R w (gZ Z) x P Q
  have e2 : ∀ Z A : ComplexSquareMatrix₂ (Fin N), dRm (gZ Z) (dRm (gZ A) fun x => w.W x) 1 = w.dW (gZ Z) * w.dW (gZ A) := fun Z A => by
    rw [funext (e A), dRm_eq ((hdR sm (gZ Z) 1).mulR (w.dW (gZ A))), e]; simp
  have := entrywiseRightDeriv_commutator sm Z A 1
  rw [e2, e2, e] at this
  simpa using this
def oK (M : Matrix δ δ ℂ) : CochainMatrix N δ := (1 : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) ⊗ₖ M
theorem oK_mul_oK (A B : Matrix δ δ ℂ) : (oK A * oK B : CochainMatrix N δ) = oK (A * B) := by
  simp only [oK, ← mul_kronecker_mul, mul_one]
theorem oK_map_sub (A B : Matrix δ δ ℂ) : (oK (A - B) : CochainMatrix N δ) = oK A - oK B := by
  ext p q; simp [oK, kroneckerMap_apply, mul_sub]
def ColumnIndexAction : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ) where
  toFun Z := mR (-oK (w.dW (gZ Z)))
  map_add' Z Z' := by
    have : w.dW (gZ (Z + Z')) = w.dW (gZ Z) + w.dW (gZ Z') := (dWRealLinear w).map_add Z Z'
    rw [this, oK, kronecker_add, neg_add, mR_map_add]; rfl
  map_smul' r Z := by
    have : w.dW (gZ (r • Z)) = r • w.dW (gZ Z) := (dWRealLinear w).map_smul r Z
    rw [this, RingHom.id_apply, ← Complex.coe_smul r (mR _), ← mR_map_smul]
    congr 1
    ext p q; simp [oK, kroneckerMap_apply]; ring
theorem Qo_eq_mR_neg_oK (Z) : (ColumnIndexAction w Z : RR (SmoothCompactKernels N δ)) = mR (-oK (w.dW (gZ Z))) := rfl
theorem lieO_columnIndexAction : LiePreservesCommutator (ColumnIndexAction (N := N) w) := fun Z A => by
  simp only [Qo_eq_mR_neg_oK, mR_mul_mR, neg_mul_neg, oK_mul_oK, dW_commutator, ← kernelMulRight_sub, oK_map_sub]
  congr 1; abel
def th : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothCompactKernels N δ) := Lo + ColumnIndexAction w
theorem th_eq (Z) : th w Z = Lo Z + ColumnIndexAction w Z := rfl
def eE (i : Sy.ιP N) : RR (SmoothCompactKernels N δ) := mR (e1 i)
def eI (i : Sy.ιP N) : RR (SmoothCompactKernels N δ) := mR ((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))
theorem kronecker_one_mul_kronecker_one (A B : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) :
    (A ⊗ₖ (1 : Matrix δ δ ℂ)) * (B ⊗ₖ (1 : Matrix δ δ ℂ)) = (A * B) ⊗ₖ (1 : Matrix δ δ ℂ) := by
  simp only [← mul_kronecker_mul, mul_one]
theorem car : CanonicalAnticommutationRelations₂ (eE (N := N) (δ := δ)) eI where
  ee i j := by
    simp only [eE, e1, mR_mul_mR, kronecker_one_mul_kronecker_one]
    rw [← mR_map_neg, ← neg_kronecker_left, eq_neg_of_add_eq_zero_left (eps_eps (R := ℂ) j i)]
  ii i j := by
    simp only [eI, mR_mul_mR, kronecker_one_mul_kronecker_one, ← transpose_mul]
    rw [← mR_map_neg, ← neg_kronecker_left, ← transpose_neg, eq_neg_of_add_eq_zero_left (eps_eps (R := ℂ) i j)]
  ie i j := by
    simp only [eI, eE, e1, mR_mul_mR, kronecker_one_mul_kronecker_one]
    rw [eq_sub_of_add_eq (eps_iota (R := ℂ) j i), sub_kronecker_left, kernelMulRight_sub]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, one_kronecker_one, mR_one_eq_one]
    · rw [if_neg (Ne.symm h), if_neg h, zero_kronecker, kernelMulRight_zero]
theorem oK_commute_kronecker_one (M : Matrix δ δ ℂ) (A : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) :
    (oK M : CochainMatrix N δ) * (A ⊗ₖ (1 : Matrix δ δ ℂ)) = (A ⊗ₖ (1 : Matrix δ δ ℂ)) * oK M := by
  simp only [oK, ← mul_kronecker_mul, one_mul, mul_one]
theorem hLQ (Z W) : Lo Z * ColumnIndexAction w W = ColumnIndexAction w W * (Lo Z : RR (SmoothCompactKernels N δ)) := rightDerivEnd_commute_mR _ _
theorem hLm (Z) (M : CochainMatrix N δ) : Lo Z * mR M = mR M * Lo Z := rightDerivEnd_commute_mR _ _
theorem hQe (Z) (A : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) : ColumnIndexAction w Z * mR (A ⊗ₖ (1 : Matrix δ δ ℂ)) = mR (A ⊗ₖ (1 : Matrix δ δ ℂ)) * ColumnIndexAction w Z := by
  simp only [Qo_eq_mR_neg_oK, mR_mul_mR, neg_mul, mul_neg, oK_commute_kronecker_one]
theorem lam_eq (a) : lam (GeneralLinearCartanBasis N) (eE (N := N) (δ := δ)) eI a = mR (-(dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ))) := by
  have d : ∀ k, ((GeneralLinearCartanBasis N).c a k k : ℂ) = 0 := fun k => by
    have e := congrFun (congrFun ((GeneralLinearCartanBasis N).c_anti a) k) k
    simp only [transpose_apply, Matrix.neg_apply] at e
    have : (GeneralLinearCartanBasis N).c a k k = 0 := by linarith
    simp [this]
  have e : ∑ k, ∑ l, ((GeneralLinearCartanBasis N).c a k l : ℂ) • ((eps ℂ l)ᵀ * eps ℂ k) = -dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) := by
    simp only [dLam, map_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [eq_sub_of_add_eq' (eps_iota (R := ℂ) k l)]
    by_cases h : k = l
    · subst h; simp [d]
    · simp [h]
  simp only [lam, eE, eI, e1, mR_mul_mR, kronecker_one_mul_kronecker_one, ← mR_map_smul, ← mR_finset_sum]
  rw [← neg_kronecker_left, ← e]
  simp only [sum_kronecker_left₂, smul_kronecker]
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
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.Sy
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem hX {Z : (SymmetricComplexGL N).g} {y : Sy.ιK N → ℝ} (hZ : Z.1 = ∑ a, y a • ((SymmetricComplexGL N).X a).1) (t : ℝ) : (SymmetricComplexGL N).ex Z t ∈ (SymmetricComplexGL N).K := by
  refine exp_skewHermitian_mem_unitary ?_ t
  rw [hZ, conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_smul, star_trivial]
  exact (congrArg (y a • ·) (conjTranspose_Xv_eq_neg a)).trans (smul_neg _ _)
def CompactActionDeriv (Z : (SymmetricComplexGL N).g) (y : Sy.ιK N → ℝ) : CochainMatrix N δ :=
  dLam ((∑ a, y a • (SymmetricComplexGL N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) + oK (w.dW Z)
theorem kA_one_eq_one : kA w (1 : GC N) = 1 := by
  have : (Lam ((SymmetricComplexGL N).adp 1)).map Complex.ofReal = 1 := LC_one
  rw [kA, this, map_one, one_kronecker_one]
theorem kA_mul_of_mem_K {g g' : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hg' : g' ∈ (SymmetricComplexGL N).K) : kA w (g * g') = kA w g * kA w g' := by
  have : (Lam ((SymmetricComplexGL N).adp (g * g'))).map Complex.ofReal = (Lam ((SymmetricComplexGL N).adp g)).map Complex.ofReal * (Lam ((SymmetricComplexGL N).adp g')).map Complex.ofReal :=
    LC_mul hg hg'
  rw [kA, this, map_mul, mul_kronecker_mul]; rfl
theorem hasDerivAt_kA_exp {Z : (SymmetricComplexGL N).g} {y : Sy.ιK N → ℝ} (hZ : Z.1 = ∑ a, y a • ((SymmetricComplexGL N).X a).1) (P Q : CochainIndex N δ) :
    HasDerivAt (fun t => kA w ((SymmetricComplexGL N).ex Z t) P Q) (CompactActionDeriv w Z y P Q) 0 := by
  have h1 : ∀ P Q, HasDerivAt (fun t => LC (SymmetricComplexGL N) ((SymmetricComplexGL N).ex Z t) P Q) (dLam ((∑ a, y a • (SymmetricComplexGL N).c a).map Complex.ofReal) P Q) 0 := fun P Q => by
    have := (hasDerivAt_Lam (fun t => (SymmetricComplexGL N).adp ((SymmetricComplexGL N).ex Z t)) (∑ a, y a • (SymmetricComplexGL N).c a) 0 (fun i j => by
      simpa [(SymmetricComplexGL N).toLG.ex_zero, adp_one_mul_hasDerivAt.2.1] using UnitaryBaseChange.UCs.hasDerivAt_adp_one_parameter (S := SymmetricComplexGL N) Z y hZ (hX hZ) i j) P Q).ofReal_comp
    refine this.congr_deriv ?_
    rw [(SymmetricComplexGL N).toLG.ex_zero, adp_one_mul_hasDerivAt.2.1, Lam_one, mul_one]
    simp [dLam, Matrix.sum_apply, mul_apply, ← eps_map Complex.ofRealHom]
  have h2 := (h1 P.1 Q.1).fun_mul (w.hasDerivAtCoefficient Z P.2 Q.2)
  refine h2.congr_deriv ?_
  simp only [(SymmetricComplexGL N).toLG.ex_zero, LC_one, map_one, CompactActionDeriv, oK, Matrix.add_apply, kroneckerMap_apply]
theorem hkA {Z : (SymmetricComplexGL N).g} {y : Sy.ιK N → ℝ} (hZ : Z.1 = ∑ a, y a • ((SymmetricComplexGL N).X a).1) :
    HasEntrywiseDerivAlong (fun t => (SymmetricComplexGL N).ex Z t) (kA w) (CompactActionDeriv w Z y) := fun P Q => hasDerivAt_kA_exp w hZ P Q
def HasEntrywiseDerivAt {X Y : Type} (f : ℝ → Matrix X Y ℂ) (D : Matrix X Y ℂ) (τ : ℝ) : Prop := ∀ P Q, HasDerivAt (fun t => f t P Q) (D P Q) τ
theorem HasEntrywiseDerivAt.mul {X Y W : Type} [Fintype Y] {f : ℝ → Matrix X Y ℂ} {g : ℝ → Matrix Y W ℂ} {D D' τ} (h : HasEntrywiseDerivAt f D τ) (h' : HasEntrywiseDerivAt g D' τ) :
    HasEntrywiseDerivAt (fun t => f t * g t) (D * g τ + f τ * D') τ := fun P Q => by
  simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (h P j).fun_mul (h' j Q)
theorem inv_of_eqR (k : SmoothCompactKernels N δ) (h : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, k.1 (x * g) = k.1 x * kA w g) :
    ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k := by
  intro a
  have hZ : ((SymmetricComplexGL N).X a).1 = ∑ b, (Pi.single a 1 : Sy.ιK N → ℝ) b • ((SymmetricComplexGL N).X b).1 := by
    simp [Pi.single_apply, ite_smul]
  have e : dRm ((SymmetricComplexGL N).X a) k.1 = fun x => k.1 x * CompactActionDeriv w ((SymmetricComplexGL N).X a) (Pi.single a 1) := funext fun x =>
    dRm_eq fun P Q => by
      have := (hkA w hZ).mulL (k.1 x) P Q
      simpa only [← h _ (hX hZ _)] using this
  have e2 : ∑ b, (Pi.single a 1 : Sy.ιK N → ℝ) b • (SymmetricComplexGL N).c b = (GeneralLinearCartanBasis N).c a := by
    simp [Pi.single_apply, ite_smul]; rfl
  rw [lam_eq]
  refine smoothCompactKernels_ext fun x => ?_
  show dRm ((SymmetricComplexGL N).X a) k.1 x + k.1 x * -oK (w.dW ((SymmetricComplexGL N).X a)) + k.1 x * -(dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) = 0
  rw [e]
  simp only [CompactActionDeriv, e2, mul_add, mul_neg]
  abel
theorem entrywiseRightDeriv_eq_mul_compactActionDeriv (k : SmoothCompactKernels N δ) (h : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k) {Z : (SymmetricComplexGL N).g} {y : Sy.ιK N → ℝ}
    (hZ : Z.1 = ∑ a, y a • ((SymmetricComplexGL N).X a).1) (x) : dRm Z k.1 x = k.1 x * CompactActionDeriv w Z y := by
  have e0 : th w Z.1 = ∑ a, y a • th w ((SymmetricComplexGL N).X a).1 := by rw [hZ]; simp only [map_sum, map_smul]
  have e1 : ∀ a, th w ((SymmetricComplexGL N).X a).1 k = mR (dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) k := fun a => by
    have := h a
    rw [lam_eq, mR_map_neg, LinearMap.neg_apply] at this
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)
  have e2 : th w Z.1 k = mR (dLam ((∑ a, y a • (SymmetricComplexGL N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) k := by
    rw [e0, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, e1]
    rw [UnitaryBaseChange.UCs.dLam_lin (S := SymmetricComplexGL N) y, sum_kronecker_left₂, mR_finset_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_kronecker, mR_map_smul, LinearMap.smul_apply, Complex.coe_smul]
    rfl
  have e3 := congrArg (fun u : SmoothCompactKernels N δ => u.1 x) e2
  have e4 : dRm Z k.1 x + k.1 x * -oK (w.dW Z) = k.1 x * dLam ((∑ a, y a • (SymmetricComplexGL N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) := e3
  rw [CompactActionDeriv, mul_add, ← e4]
  simp
theorem eqR_of_inv (k : SmoothCompactKernels N δ) (h : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k) (g : GC N) (hg : g ∈ (SymmetricComplexGL N).K) (x) :
    k.1 (x * g) = k.1 x * kA w g := by
  have key : ∀ {Z : (SymmetricComplexGL N).g} {y : Sy.ιK N → ℝ}, Z.1 = ∑ a, y a • ((SymmetricComplexGL N).X a).1 → ∀ t x, k.1 (x * (SymmetricComplexGL N).ex Z t) = k.1 x * kA w ((SymmetricComplexGL N).ex Z t) := by
    intro Z y hZ t x
    have a1 : ∀ τ, HasEntrywiseDerivAt (fun t => k.1 (x * (SymmetricComplexGL N).ex Z t)) (k.1 (x * (SymmetricComplexGL N).ex Z τ) * CompactActionDeriv w Z y) τ := fun τ P Q => by
      have h1 := hdR k.2.1 Z (x * (SymmetricComplexGL N).ex Z τ) P Q
      rw [entrywiseRightDeriv_eq_mul_compactActionDeriv w k h hZ] at h1
      rw [← sub_self τ] at h1
      refine (h1.comp_sub_const τ τ).congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [mul_assoc, ← (SymmetricComplexGL N).toLG.ex_add]
      ring_nf
    have a2 : ∀ τ, HasEntrywiseDerivAt (fun t => kA w ((SymmetricComplexGL N).ex Z (-t))) (-(CompactActionDeriv w Z y * kA w ((SymmetricComplexGL N).ex Z (-τ)))) τ := fun τ P Q => by
      have h00 : ∀ P Q, HasDerivAt (fun u : ℝ => kA w ((SymmetricComplexGL N).ex Z (-u)) P Q) (-CompactActionDeriv w Z y P Q) 0 := fun P Q => by
        have h := hasDerivAt_kA_exp w hZ P Q
        have h' : HasDerivAt (fun t => kA w ((SymmetricComplexGL N).ex Z t) P Q) (CompactActionDeriv w Z y P Q) (-(0 : ℝ)) := by simpa using h
        simpa [Function.comp_def] using HasDerivAt.scomp (0 : ℝ) h' (hasDerivAt_neg 0)
      have h1 : HasDerivAt (fun u : ℝ => (kA w ((SymmetricComplexGL N).ex Z (-u)) * kA w ((SymmetricComplexGL N).ex Z (-τ))) P Q)
          ((-CompactActionDeriv w Z y * kA w ((SymmetricComplexGL N).ex Z (-τ))) P Q) 0 := by
        simp only [mul_apply, Matrix.neg_apply]
        exact HasDerivAt.fun_sum fun j _ => (h00 P j).mul_const _
      rw [← sub_self τ] at h1
      have h2 := h1.comp_sub_const τ τ
      rw [neg_mul] at h2
      refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [← kA_mul_of_mem_K w (hX hZ _) (hX hZ _), ← (SymmetricComplexGL N).toLG.ex_add]
      congr 4; ring
    have a3 : ∀ τ, HasEntrywiseDerivAt (fun t => k.1 (x * (SymmetricComplexGL N).ex Z t) * kA w ((SymmetricComplexGL N).ex Z (-t))) 0 τ := fun τ => by
      have := (a1 τ).mul (a2 τ)
      have e : k.1 (x * (SymmetricComplexGL N).ex Z τ) * CompactActionDeriv w Z y * kA w ((SymmetricComplexGL N).ex Z (-τ)) + k.1 (x * (SymmetricComplexGL N).ex Z τ) * -(CompactActionDeriv w Z y * kA w ((SymmetricComplexGL N).ex Z (-τ))) = 0 := by
        rw [mul_neg, Matrix.mul_assoc, add_neg_cancel]
      rwa [e] at this
    have c : k.1 (x * (SymmetricComplexGL N).ex Z t) * kA w ((SymmetricComplexGL N).ex Z (-t)) = k.1 x := Matrix.ext fun P Q => by
      have := is_const_of_deriv_eq_zero (fun τ => (a3 τ P Q).differentiableAt) (fun τ => (a3 τ P Q).deriv) t 0
      simpa [(SymmetricComplexGL N).toLG.ex_zero, kA_one_eq_one] using this
    have i : kA w ((SymmetricComplexGL N).ex Z (-t)) * kA w ((SymmetricComplexGL N).ex Z t) = 1 := by
      rw [← kA_mul_of_mem_K w (hX hZ _) (hX hZ _), ← (SymmetricComplexGL N).toLG.ex_add, neg_add_cancel, (SymmetricComplexGL N).toLG.ex_zero, kA_one_eq_one]
    rw [← c, mul_assoc, i, mul_one]
  have : g ∈ (SymmetricComplexGL N).K ∧ ∀ x, k.1 (x * g) = k.1 x * kA w g := by
    have hk := (SymmetricComplexGL N).genK g hg
    clear hg
    induction hk using Subgroup.closure_induction generalizing x with
    | mem u hu =>
      obtain ⟨Z, t, y, hZ, rfl⟩ := hu
      exact ⟨hX hZ t, key hZ t⟩
    | one => exact ⟨one_mem _, fun x => by simp [kA_one_eq_one]⟩
    | mul u v _ _ hu hv =>
      exact ⟨mul_mem (hu x).1 (hv x).1, fun x => by
        rw [← mul_assoc, (hv x).2, (hu x).2, kA_mul_of_mem_K w (hu x).1 (hv x).1, mul_assoc]⟩
    | inv u _ hu =>
      refine ⟨inv_mem (hu x).1, fun x => ?_⟩
      have e : kA w u⁻¹ * kA w u = 1 := by
        rw [← kA_mul_of_mem_K w (inv_mem (hu x).1) (hu x).1, inv_mul_cancel, kA_one_eq_one]
      have e' : kA w u * kA w u⁻¹ = 1 := by
        rw [← kA_mul_of_mem_K w (hu x).1 (inv_mem (hu x).1), mul_inv_cancel, kA_one_eq_one]
      have := (hu x).2 (x * u⁻¹)
      rw [inv_mul_cancel_right] at this
      rw [this, mul_assoc, e', mul_one]
  exact this.2 x
end TwistedTraceFormula.GelfandInvariantAction₂
end
end
