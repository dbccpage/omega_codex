import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Statement
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ActionOnCochains
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.GelfandInvariantAction₂
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι ν κ C : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [LinearOrder ν] [Fintype κ]
  [AddCommGroup C] [Module ℂ C]
variable {B : RealCartanDecompositionBases ι ν κ} {θ Lo Qo : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C} {E I : ν → RR C}
def WignerHomotopyOperator (B : RealCartanDecompositionBases ι ν κ) (Lo Qo : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) (I : ν → RR C) (m : ℕ) (c : C) : C := nu Lo Qo m (hh B I c)
theorem hh_map_add (c c' : C) : hh B I (c + c') = hh B I c + hh B I c' := by
  ext A; simp [hA, smul_add, Finset.sum_add_distrib]
theorem wignerHomotopy_zero : hh B I (0 : C) = 0 := by ext A; simp [hA]
theorem wignerHomotopy_neg (c : C) : hh B I (-c) = -hh B I c := by ext A; simp [hA]
theorem HC_add (m : ℕ) (c c' : C) : WignerHomotopyOperator B Lo Qo I m (c + c') = WignerHomotopyOperator B Lo Qo I m c + WignerHomotopyOperator B Lo Qo I m c' := by
  simp [WignerHomotopyOperator, hh_map_add]
theorem HC_neg (m : ℕ) (c : C) : WignerHomotopyOperator B Lo Qo I m (-c) = -WignerHomotopyOperator B Lo Qo I m c := by
  simp [WignerHomotopyOperator, wignerHomotopy_neg]
theorem HC_sub (m : ℕ) (c c' : C) : WignerHomotopyOperator B Lo Qo I m (c - c') = WignerHomotopyOperator B Lo Qo I m c - WignerHomotopyOperator B Lo Qo I m c' := by
  rw [sub_eq_add_neg, HC_add, HC_neg, ← sub_eq_add_neg]
theorem hh_apply_of_commute {T : RR C} (hT : ∀ i, I i * T = T * I i) (c : C) :
    hh B I (T c) = T.restrictScalars ℝ ∘ₗ hh B I c := by
  ext A
  simp only [hA, LinearMap.comp_apply, LinearMap.coe_restrictScalars, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Module.End.mul_apply, hT, Module.End.mul_apply]
theorem HC_T {T : RR C} (hL : ∀ Z, Lo Z * T = T * Lo Z) (hQ : ∀ Z, Qo Z * T = T * Qo Z)
    (hT : ∀ i, I i * T = T * I i) (m : ℕ) (c : C) : WignerHomotopyOperator B Lo Qo I m (T c) = T (WignerHomotopyOperator B Lo Qo I m c) := by
  rw [WignerHomotopyOperator, hh_apply_of_commute hT, nu_T hL hQ]; rfl
theorem HC_G {T : RR C} (hL : ∀ Z, Lo Z * T = T * Lo Z) (hQ : ∀ Z, Qo Z * T = T * Qo Z)
    (hT : ∀ i, T * I i = I i * T + I i) (m : ℕ) (c : C) :
    T (WignerHomotopyOperator B Lo Qo I m c) = WignerHomotopyOperator B Lo Qo I m (T c) + WignerHomotopyOperator B Lo Qo I m c := by
  have : T.restrictScalars ℝ ∘ₗ hh B I c = hh B I (T c) + hh B I c := by
    ext A
    simp only [hA, LinearMap.comp_apply, LinearMap.coe_restrictScalars, map_sum, map_smul, LinearMap.add_apply,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Module.End.mul_apply, hT]; rfl
  rw [WignerHomotopyOperator, ← nu_T hL hQ, this, map_add]; rfl
variable (hc : CanonicalAnticommutationRelations₂ E I) (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hL : LiePreservesCommutator Lo) (hQ : LiePreservesCommutator Qo) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z)
  (hLE : ∀ Z i, Lo Z * E i = E i * Lo Z) (hQE : ∀ Z i, Qo Z * E i = E i * Qo Z)
  (hLI : ∀ Z i, Lo Z * I i = I i * Lo Z) (hQI : ∀ Z i, Qo Z * I i = I i * Qo Z)
include hc hθ hL hQ hLQ hLE hQE hLI hQI in
theorem wigner_homotopy_identity {c : C} (h : Inv B θ E I c) (m : ℕ) : (LL Lo ^ m).trace c - (NegTransposeHolomorphicMatrix Qo ^ m).trace c =
    ceDifferential B θ E (WignerHomotopyOperator B Lo Qo I m c) + WignerHomotopyOperator B Lo Qo I m (ceDifferential B θ E c) := by
  have hI : ∀ Z i, θ Z * I i = I i * θ Z := fun Z i => by rw [hθ, add_mul, mul_add, hLI, hQI]
  rw [← nu_ac hθ hLQ, ← cartan_homotopy_formula hc hI h, map_add]
  congr 1
  simp only [ddW', map_sum, ceDifferential, WignerHomotopyOperator]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nu_T (hLE · i) (hQE · i), nu_thp_comm hθ hL hQ hLQ]
include hc hθ hL hQ hLQ hLI hQI in
theorem HC_inv (hLl : ∀ Z a, Lo Z * lam B E I a = lam B E I a * Lo Z) (hQl : ∀ Z a, Qo Z * lam B E I a = lam B E I a * Qo Z)
    {c : C} (h : Inv B θ E I c) (m : ℕ) : Inv B θ E I (WignerHomotopyOperator B Lo Qo I m c) := by
  have hI : ∀ Z i, θ Z * I i = I i * θ Z := fun Z i => by rw [hθ, add_mul, mul_add, hLI, hQI]
  intro a
  rw [WignerHomotopyOperator, ← nu_thp_comm hθ hL hQ hLQ, ← nu_T (hLl · a) (hQl · a), ← map_add, h_inv hc hI h a, map_zero]
theorem tr_T {T : RR C} {P : Matrix ι ι (RR C)} (h : adT T P = 0) : P.trace * T = T * P.trace := by
  simp only [trace, diag, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrFun (congrFun h a) a
  simp only [adT, of_apply, Matrix.zero_apply, sub_eq_zero] at this
  exact this.symm
theorem tr_ad {T : RR C} {M : ComplexSquareMatrix₂ ι} {P : Matrix ι ι (RR C)} (h : adT T P = sc C M * P - P * sc C M) : P.trace * T = T * P.trace := by
  have e : (adT T P).trace = T * P.trace - P.trace * T := by
    simp [adT, trace, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have t : (sc C M * P).trace = (P * sc C M).trace := by
    simp only [trace, diag, mul_apply, sc, map_apply, Algebra.commutes]
    exact Finset.sum_comm
  rw [h, trace_sub, t, sub_self] at e
  exact (sub_eq_zero.1 e.symm).symm
theorem trace_LL_pow_commute {T : RR C} (h : ∀ Z, Lo Z * T = T * Lo Z) (m : ℕ) : (LL Lo ^ m).trace * T = T * (LL Lo ^ m).trace :=
  tr_T (adT_pow_eq_zero (adT_LL_eq_zero h) m)
theorem trace_QQ_pow_commute {T : RR C} (h : ∀ Z, Qo Z * T = T * Qo Z) (m : ℕ) : (NegTransposeHolomorphicMatrix Qo ^ m).trace * T = T * (NegTransposeHolomorphicMatrix Qo ^ m).trace :=
  tr_T (adT_pow_eq_zero (adT_negTransposeHolomorphicMatrix_eq_zero h) m)
theorem trace_LL_pow_commute_theta (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hL : LiePreservesCommutator Lo) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z) (m : ℕ) (Z : ComplexSquareMatrix₂ ι) :
    (LL Lo ^ m).trace * θ Z = θ Z * (LL Lo ^ m).trace := tr_ad (adT_pow_eq_commutator _ _ _ (adL hθ hL hLQ Z) m)
theorem trace_QQ_pow_commute_theta (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (hQ : LiePreservesCommutator Qo) (hLQ : ∀ Z W, Lo Z * Qo W = Qo W * Lo Z) (m : ℕ) (Z : ComplexSquareMatrix₂ ι) :
    (NegTransposeHolomorphicMatrix Qo ^ m).trace * θ Z = θ Z * (NegTransposeHolomorphicMatrix Qo ^ m).trace := tr_ad (adT_pow_eq_commutator _ _ _ (adQ hθ hQ hLQ Z) m)
end TwistedTraceFormula.GelfandInvariantAction₂
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.GelfandInvariantAction₂
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pow_walk {R : Type} [Ring R] (M : Matrix ι ι R) : ∀ (n : ℕ) (a b : ι), (M ^ (n + 1)) a b =
    ∑ t : Fin n → ι, (List.ofFn fun j : Fin (n + 1) => M ((Fin.cons a t : Fin (n + 1) → ι) j) ((Fin.snoc t b : Fin (n + 1) → ι) j)).prod
  | 0, a, b => by simp [Fin.snoc]
  | n + 1, a, b => by
    rw [pow_succ', mul_apply]
    simp only [pow_walk M n, Finset.mul_sum]
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [List.ofFn_succ, List.prod_cons, ← Fin.cons_snoc_eq_snoc_cons]
    simp
theorem rot_cons {n : ℕ} (a : ι) (t : Fin n → ι) (j : Fin (n + 1)) :
    (Fin.cons a t : Fin (n + 1) → ι) (finRotate (n + 1) j) = (Fin.snoc t a : Fin (n + 1) → ι) j := by
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp
theorem tr_walk {R : Type} [Ring R] (M : Matrix ι ι R) (n : ℕ) : (M ^ (n + 1)).trace =
    ∑ i : Fin (n + 1) → ι, (List.ofFn fun j : Fin (n + 1) => M (i j) (i (finRotate (n + 1) j))).prod := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  simp only [trace, diag, pow_walk]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, rot_cons]
variable {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem fold_prod {X : Type} (f : X → V → V) (P : X → Module.End ℂ V) (hf : ∀ x v, f x v = P x v) (l : List X) (v : V) :
    l.foldr f v = (l.map P).prod v := by
  induction l with
  | nil => simp
  | cons p t ih => simp [hf, ih]
theorem gelfandInvariant_eq_trace_pow (D : Matrix (Fin N) (Fin N) ℂ → V → V) (h : Bool) (Mh : Matrix (Fin N) (Fin N) (Module.End ℂ V))
    (hM : ∀ a b v, hp D h a b v = Mh a b v) (n : ℕ) (v : V) :
    gelfandInvariant₂ D h false (n + 1) v = (Mh ^ (n + 1)).trace v ∧ gelfandInvariant₂ D h true (n + 1) v = (Mhᵀ ^ (n + 1)).trace v := by
  simp only [gel_eq_sum_foldr, tr_walk, LinearMap.sum_apply]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    rw [fold_prod (fun (p : Fin N × Fin N) u => hp D h p.1 p.2 u) (fun p => Mh p.1 p.2) (fun _ _ => hM _ _ _)] <;>
    simp [wl, List.map_ofFn, Function.comp_def]
variable {C : Type} [AddCommGroup C] [Module ℂ C]
def hF {M : Type} [AddCommGroup M] [Module ℝ M] : Bool → (ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] M) → (ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] M)
  | true, F => F
  | false, F => F ∘ₗ cj
theorem hp_eq_LL_hF (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C) (h : Bool) (a b : Fin N) (v : C) :
    hp (fun Z v => F Z v) h a b v = LL (hF h F) a b v := by
  cases h
  · simp only [hp, LL, hF, of_apply, complexLinearPart, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, cj_single_one, cj_I_smul_single, Eab,
      map_neg, smul_neg, sub_neg_eq_add, LinearMap.smul_apply, LinearMap.add_apply, Bool.false_eq_true, if_false]
  · simp only [hp, LL, hF, of_apply, complexLinearPart, LinearMap.coe_mk, AddHom.coe_mk, Eab, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, if_true,
      neg_smul, sub_eq_add_neg]
theorem QQ_eq_neg_transpose_LL (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C) : NegTransposeHolomorphicMatrix F = -(LL F)ᵀ := by
  ext a b; rfl
theorem gel_false_eq_trace_LL_pow (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C) (h : Bool) (n : ℕ) (v : C) :
    gelfandInvariant₂ (fun Z v => F Z v) h false (n + 1) v = (LL (hF h F) ^ (n + 1)).trace v :=
  (gelfandInvariant_eq_trace_pow _ h _ (hp_eq_LL_hF F h) n v).1
theorem gel_true_eq_trace_QQ_pow (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C) (h : Bool) (n : ℕ) (v : C) :
    gelfandInvariant₂ (fun Z v => F Z v) h true (n + 1) v = (-1 : ℂ) ^ (n + 1) • (NegTransposeHolomorphicMatrix (hF h F) ^ (n + 1)).trace v := by
  have e : NegTransposeHolomorphicMatrix (hF h F) = (-1 : ℂ) • (LL (hF h F))ᵀ := by rw [QQ_eq_neg_transpose_LL]; simp
  rw [(gelfandInvariant_eq_trace_pow _ h _ (hp_eq_LL_hF F h) n v).2, e, smul_pow, trace_smul, LinearMap.smul_apply, smul_smul, ← mul_pow]
  simp
variable {ν κ : Type} [Fintype ν] [LinearOrder ν] [Fintype κ]
def hB : Bool → RealCartanDecompositionBases (Fin N) ν κ → RealCartanDecompositionBases (Fin N) ν κ
  | true, B => B
  | false, B => B.cjB
variable {B : RealCartanDecompositionBases (Fin N) ν κ} {θ Lo Qo : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C} {E I : ν → RR C}
theorem hF_add (hθ : ∀ Z, θ Z = Lo Z + Qo Z) (h : Bool) (Z) : hF h θ Z = hF h Lo Z + hF h Qo Z := by
  cases h <;> simp [hF, hθ]
theorem hF_lie (hL : LiePreservesCommutator Lo) (h : Bool) : LiePreservesCommutator (hF h Lo) := by
  cases h
  · intro Z A; simp only [hF, LinearMap.comp_apply]; rw [entrywiseConj_sub, entrywiseConj_mul, entrywiseConj_mul, hL]
  · exact hL
theorem lam_h (h : Bool) (a : κ) : lam (hB h B) E I a = lam B E I a := by cases h <;> rfl
theorem inv_h (h : Bool) (c : C) : Inv (hB h B) (hF h θ) E I c ↔ Inv B θ E I c := by
  cases h
  · refine forall_congr' fun a => ?_
    show θ (cj (cj (B.X a))) c + lam B E I a c = 0 ↔ _
    rw [entrywiseConj_entrywiseConj]
  · rfl
theorem ceDifferential_hB_hF (h : Bool) (c : C) : ceDifferential (hB h B) (hF h θ) E c = ceDifferential B θ E c := by
  cases h
  · show ∑ i, E i (θ (cj (cj (B.Y i))) c) = _
    simp only [entrywiseConj_entrywiseConj]; rfl
  · rfl
end TwistedTraceFormula.GelfandInvariantAction₂
end
end
section
open Matrix Filter Topology Function
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.GelfandInvariantAction₂
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {N : ℕ} {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
theorem smE {k : GC N → Matrix X Y ℂ} (h : SmK k) (P Q) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => k x P Q := fun x => h P Q x
theorem smoothKernel_of_entries {k : GC N → Matrix X Y ℂ} (h : ∀ P Q, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => k x P Q) : SmK k := fun P Q x => h P Q x
theorem smoothKernel_mul_const {k : GC N → Matrix X Y ℂ} (h : SmK k) (M : Matrix Y W ℂ) : SmK fun x => k x * M := smoothKernel_of_entries fun P Q => by
  simp only [mul_apply]
  have : ∀ j, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => k x P j * M j Q := fun j =>
    (smE h P j).comp (f := fun z => z * M j Q) (contDiff_id.mul contDiff_const)
  exact IsLocallySmoothRestriction.sum _ this
theorem smoothKernel_const_mul {k : GC N → Matrix X Y ℂ} (h : SmK k) (M : Matrix W X ℂ) : SmK fun x => M * k x := smoothKernel_of_entries fun P Q => by
  simp only [mul_apply]
  have : ∀ j, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => M P j * k x j Q := fun j =>
    (smE h j Q).comp (f := fun z => M P j * z) (contDiff_const.mul contDiff_id)
  exact IsLocallySmoothRestriction.sum _ this
def HasEntrywiseDerivAlong (γ : ℝ → GC N) (k : GC N → Matrix X Y ℂ) (D : Matrix X Y ℂ) : Prop :=
  ∀ P Q, HasDerivAt (fun t => k (γ t) P Q) (D P Q) 0
variable {γ : ℝ → GC N} {k k' : GC N → Matrix X Y ℂ} {D D' : Matrix X Y ℂ}
theorem HasEntrywiseDerivAlong.add (h : HasEntrywiseDerivAlong γ k D) (h' : HasEntrywiseDerivAlong γ k' D') : HasEntrywiseDerivAlong γ (k + k') (D + D') := fun P Q => (h P Q).fun_add (h' P Q)
theorem HasEntrywiseDerivAlong.smul (c : ℂ) (h : HasEntrywiseDerivAlong γ k D) : HasEntrywiseDerivAlong γ (c • k) (c • D) := fun P Q => (h P Q).const_mul c
theorem HasEntrywiseDerivAlong.mulR (h : HasEntrywiseDerivAlong γ k D) (M : Matrix Y W ℂ) : HasEntrywiseDerivAlong γ (fun x => k x * M) (D * M) := fun P Q => by
  simp only [mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (h P j).mul_const _
theorem HasEntrywiseDerivAlong.mulL (h : HasEntrywiseDerivAlong γ k D) (M : Matrix W X ℂ) : HasEntrywiseDerivAlong γ (fun x => M * k x) (M * D) := fun P Q => by
  simp only [mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (h j Q).const_mul _
theorem hdR (h : SmK k) (Z x) : HasEntrywiseDerivAlong (fun t => x * (SymmetricComplexGL N).ex Z t) k (dRm Z k x) := fun P Q => (smE h P Q).hR Z x
theorem hdL (h : SmK k) (Z x) : HasEntrywiseDerivAlong (fun t => (SymmetricComplexGL N).ex Z t * x) k (entrywiseLeftDeriv Z k x) := fun P Q => (smE h P Q).hL Z x
theorem dRm_eq {Z x} (h : HasEntrywiseDerivAlong (fun t => x * (SymmetricComplexGL N).ex Z t) k D) : dRm Z k x = D :=
  Matrix.ext fun P Q => (h P Q).deriv
theorem dLm_eq {Z x} (h : HasEntrywiseDerivAlong (fun t => (SymmetricComplexGL N).ex Z t * x) k D) : entrywiseLeftDeriv Z k x = D :=
  Matrix.ext fun P Q => (h P Q).deriv
theorem smoothKernel_entrywiseRightDeriv (h : SmK k) (Z) : SmK (dRm Z k) := smoothKernel_of_entries fun P Q => (smE h P Q).smooth_rightLieDerivative Z
theorem SmK_dLm (h : SmK k) (Z) : SmK (entrywiseLeftDeriv Z k) := smoothKernel_of_entries fun P Q => (smE h P Q).dL Z
theorem ex_cont (Z : (SymmetricComplexGL N).g) : Continuous fun t => (SymmetricComplexGL N).ex Z t :=
  continuous_iff_continuousAt.2 fun t => (SymmetricComplexGL N).emb.isInducing.continuousAt_iff.2 ((SymmetricComplexGL N).toLG.ex_d Z t).continuousAt
theorem support_entrywiseRightDeriv_subset (Z) (k : GC N → Matrix X Y ℂ) : support (dRm Z k) ⊆ tsupport k := fun x hx => by
  by_contra h
  have e := notMem_tsupport_iff_eventuallyEq.1 h
  have c : ContinuousAt (fun t => x * (SymmetricComplexGL N).ex Z t) 0 := ((ex_cont Z).const_mul x |>.continuousAt)
  have : Tendsto (fun t => x * (SymmetricComplexGL N).ex Z t) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt, (SymmetricComplexGL N).toLG.ex_zero] using c
  refine hx (dRm_eq (D := 0) fun P Q => (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [this.eventually e] with t ht
  simp [ht]
theorem support_entrywiseLeftDeriv_subset (Z) (k : GC N → Matrix X Y ℂ) : support (entrywiseLeftDeriv Z k) ⊆ tsupport k := fun x hx => by
  by_contra h
  have e := notMem_tsupport_iff_eventuallyEq.1 h
  have c : ContinuousAt (fun t => (SymmetricComplexGL N).ex Z t * x) 0 := ((ex_cont Z).mul_const x |>.continuousAt)
  have : Tendsto (fun t => (SymmetricComplexGL N).ex Z t * x) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt, (SymmetricComplexGL N).toLG.ex_zero] using c
  refine hx (dLm_eq (D := 0) fun P Q => (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [this.eventually e] with t ht
  simp [ht]
variable (N) (δ : Type) [Fintype δ] [DecidableEq δ]
def SmoothCompactKernels : Submodule ℂ (GC N → CochainMatrix N δ) where
  carrier := {k | SmK k ∧ HasCompactSupport k}
  add_mem' {a b} ha hb := ⟨smoothKernel_of_entries fun P Q => (smE ha.1 P Q).add (smE hb.1 P Q), ha.2.add hb.2⟩
  zero_mem' := ⟨smoothKernel_of_entries fun P Q => smooth_const_lieGroup _, HasCompactSupport.zero⟩
  smul_mem' c a h := ⟨smoothKernel_of_entries fun P Q => (smE h.1 P Q).comp (contDiff_const.mul contDiff_id), h.2.smul_left⟩
variable {N δ}
theorem smoothCompactKernels_ext {a b : SmoothCompactKernels N δ} (h : ∀ x, a.1 x = b.1 x) : a = b := Subtype.ext (funext h)
def rightDerivEnd (Z : (SymmetricComplexGL N).g) : Module.End ℂ (SmoothCompactKernels N δ) where
  toFun k := ⟨dRm Z k.1, smoothKernel_entrywiseRightDeriv k.2.1 Z, k.2.2.mono' (support_entrywiseRightDeriv_subset Z k.1)⟩
  map_add' a b := smoothCompactKernels_ext fun x => dRm_eq ((hdR a.2.1 Z x).add (hdR b.2.1 Z x))
  map_smul' c a := smoothCompactKernels_ext fun x => dRm_eq ((hdR a.2.1 Z x).smul c)
def dLo (Z : (SymmetricComplexGL N).g) : Module.End ℂ (SmoothCompactKernels N δ) where
  toFun k := ⟨entrywiseLeftDeriv Z k.1, SmK_dLm k.2.1 Z, k.2.2.mono' (support_entrywiseLeftDeriv_subset Z k.1)⟩
  map_add' a b := smoothCompactKernels_ext fun x => dLm_eq ((hdL a.2.1 Z x).add (hdL b.2.1 Z x))
  map_smul' c a := smoothCompactKernels_ext fun x => dLm_eq ((hdL a.2.1 Z x).smul c)
def mR (M : CochainMatrix N δ) : Module.End ℂ (SmoothCompactKernels N δ) where
  toFun k := ⟨fun x => k.1 x * M, smoothKernel_mul_const k.2.1 M, k.2.2.mono fun x hx h => hx (by simp [h])⟩
  map_add' a b := smoothCompactKernels_ext fun x => by simp [add_mul]
  map_smul' c a := smoothCompactKernels_ext fun x => by simp
def mL (M : CochainMatrix N δ) : Module.End ℂ (SmoothCompactKernels N δ) where
  toFun k := ⟨fun x => M * k.1 x, smoothKernel_const_mul k.2.1 M, k.2.2.mono fun x hx h => hx (by simp [h])⟩
  map_add' a b := smoothCompactKernels_ext fun x => by simp [mul_add]
  map_smul' c a := smoothCompactKernels_ext fun x => by simp
def kernelLeftTranslation (g : GC N) : Module.End ℂ (SmoothCompactKernels N δ) where
  toFun k := ⟨fun x => k.1 (g * x), smoothKernel_of_entries fun P Q => (smE k.2.1 P Q).shL g,
    k.2.2.comp_homeomorph (Homeomorph.mulLeft g)⟩
  map_add' a b := rfl
  map_smul' c a := rfl
theorem dRo_ap (Z) (k : SmoothCompactKernels N δ) : (rightDerivEnd Z k).1 = dRm Z k.1 := rfl
theorem dLo_ap (Z) (k : SmoothCompactKernels N δ) : (dLo Z k).1 = entrywiseLeftDeriv Z k.1 := rfl
theorem kernelMulRight_apply (M) (k : SmoothCompactKernels N δ) (x) : (mR M k).1 x = k.1 x * M := rfl
theorem kernelMulLeft_apply (M) (k : SmoothCompactKernels N δ) (x) : (mL M k).1 x = M * k.1 x := rfl
theorem kernelLeftTranslate_apply (g) (k : SmoothCompactKernels N δ) (x) : (kernelLeftTranslation g k).1 x = k.1 (g * x) := rfl
theorem mR_mul_mR (A B : CochainMatrix N δ) : mR A * mR B = mR (B * A) := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by
  simp [kernelMulRight_apply, Matrix.mul_assoc]
theorem kernelMulLeft_mul (A B : CochainMatrix N δ) : mL A * mL B = mL (A * B) := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by
  simp [kernelMulLeft_apply, Matrix.mul_assoc]
theorem mR_map_add (A B : CochainMatrix N δ) : mR (A + B) = mR A + mR B := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by
  simp [kernelMulRight_apply, mul_add]
theorem mR_map_neg (A : CochainMatrix N δ) : mR (-A) = -mR A := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulRight_apply]
theorem kernelMulRight_sub (A B : CochainMatrix N δ) : mR (A - B) = mR A - mR B := by
  rw [sub_eq_add_neg, mR_map_add, mR_map_neg]; exact (sub_eq_add_neg (mR A) (mR B)).symm
theorem mR_map_smul (c : ℂ) (A : CochainMatrix N δ) : mR (c • A) = c • mR A := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulRight_apply]
theorem mR_one_eq_one : mR (1 : CochainMatrix N δ) = 1 := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulRight_apply]
theorem kernelMulRight_zero : mR (0 : CochainMatrix N δ) = 0 := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulRight_apply]
theorem mR_finset_sum {J : Type} (s : Finset J) (f : J → CochainMatrix N δ) : mR (∑ j ∈ s, f j) = ∑ j ∈ s, mR (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kernelMulRight_zero]
  | insert j s hj ih => simp [Finset.sum_insert hj, mR_map_add, ih]
theorem rightDerivEnd_commute_mR (Z) (M : CochainMatrix N δ) : rightDerivEnd Z * mR M = mR M * rightDerivEnd Z := LinearMap.ext fun k => smoothCompactKernels_ext fun x =>
  dRm_eq ((hdR k.2.1 Z x).mulR M)
theorem rightDerivEnd_commute_mL (Z) (M : CochainMatrix N δ) : rightDerivEnd Z * mL M = mL M * rightDerivEnd Z := LinearMap.ext fun k => smoothCompactKernels_ext fun x =>
  dRm_eq ((hdR k.2.1 Z x).mulL M)
theorem dLo_commute_mR (Z) (M : CochainMatrix N δ) : dLo Z * mR M = mR M * dLo Z := LinearMap.ext fun k => smoothCompactKernels_ext fun x =>
  dLm_eq ((hdL k.2.1 Z x).mulR M)
theorem mL_commute_mR (A B : CochainMatrix N δ) : mL A * mR B = mR B * mL A := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by
  simp [kernelMulLeft_apply, kernelMulRight_apply, Matrix.mul_assoc]
theorem leftDeriv_mul_rightDerivEnd_comm (Z Z') : dLo Z * rightDerivEnd Z' = rightDerivEnd Z' * (dLo Z : Module.End ℂ (SmoothCompactKernels N δ)) := LinearMap.ext fun k => smoothCompactKernels_ext fun x =>
  Matrix.ext fun P Q => (smE k.2.1 P Q).dL_dR_comm Z Z' x
theorem tL_commute_mR (g) (M : CochainMatrix N δ) : kernelLeftTranslation g * mR M = mR M * kernelLeftTranslation g := rfl
theorem tL_commute_mL (g) (M : CochainMatrix N δ) : kernelLeftTranslation g * mL M = mL M * kernelLeftTranslation g := rfl
theorem tL_commute_rightDerivEnd (g Z) : kernelLeftTranslation g * rightDerivEnd Z = rightDerivEnd Z * (kernelLeftTranslation g : Module.End ℂ (SmoothCompactKernels N δ)) := LinearMap.ext fun k => smoothCompactKernels_ext fun x =>
  Matrix.ext fun P Q => dR_mul_left (L := (SymmetricComplexGL N).toLG) (φ := fun y => k.1 y P Q) Z g x
end TwistedTraceFormula.GelfandInvariantAction₂
end
end
section
open MeasureTheory Matrix Filter Topology Function Set
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.GelfandInvariantAction₂
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra LocalHarmonicAnalysis
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
section par
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem integral_rightDeriv_eq_zero₂ {ψ B : GC N → E} (Z : (SymmetricComplexGL N).g) (hψ : Continuous ψ) (cψ : HasCompactSupport ψ) (hB : Continuous B)
    (cB : HasCompactSupport B) (hd : ∀ x, HasDerivAt (fun t => ψ (x * (SymmetricComplexGL N).ex Z t)) (B x) 0) : ∫ x, B x ∂μ = 0 := by
  have ec := ex_cont (N := N) Z
  have hK : IsCompact ((fun p : GC N × ℝ => p.1 * (SymmetricComplexGL N).ex Z (-p.2)) '' (tsupport B ×ˢ Icc (-1 : ℝ) 1)) :=
    (cB.isCompact.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hB.bounded_above_of_compact_support cB
  have F' : ∀ x t, HasDerivAt (fun s => ψ (x * (SymmetricComplexGL N).ex Z s)) (B (x * (SymmetricComplexGL N).ex Z t)) t := fun x t => by
    have h1 := hd (x * (SymmetricComplexGL N).ex Z t)
    rw [← sub_self t] at h1
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [mul_assoc, ← (SymmetricComplexGL N).toLG.ex_add]
    congr 3; ring
  have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
    (F := fun t x => ψ (x * (SymmetricComplexGL N).ex Z t)) (F' := fun t x => B (x * (SymmetricComplexGL N).ex Z t)) (x₀ := 0) (s := Ioo (-1) 1)
    (bound := ((fun p : GC N × ℝ => p.1 * (SymmetricComplexGL N).ex Z (-p.2)) '' (tsupport B ×ˢ Icc (-1 : ℝ) 1)).indicator fun _ => C)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun t => (hψ.comp (by fun_prop)).aestronglyMeasurable)
    ((hψ.comp (by fun_prop)).integrable_of_hasCompactSupport (by
      simpa [(SymmetricComplexGL N).toLG.ex_zero, Function.comp_def] using cψ))
    (hB.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun x t ht => by
      by_cases hx : B (x * (SymmetricComplexGL N).ex Z t) = 0
      · by_cases hm : x ∈ ((fun p : GC N × ℝ => p.1 * (SymmetricComplexGL N).ex Z (-p.2)) '' (tsupport B ×ˢ Icc (-1 : ℝ) 1))
        · rw [indicator_of_mem hm]; exact hC _
        · rw [indicator_of_notMem hm, hx, norm_zero]
      · have : x ∈ ((fun p : GC N × ℝ => p.1 * (SymmetricComplexGL N).ex Z (-p.2)) '' (tsupport B ×ˢ Icc (-1 : ℝ) 1)) :=
          ⟨(x * (SymmetricComplexGL N).ex Z t, t), ⟨subset_tsupport _ hx, ⟨ht.1.le, ht.2.le⟩⟩, by
            simp [mul_assoc, ← ex_neg' (L := (SymmetricComplexGL N).toLG)]⟩
        rw [indicator_of_mem this]; exact hC _)
    (((continuous_const.continuousOn).integrableOn_compact hK).integrable_indicator hK.measurableSet)
    (.of_forall fun x t _ => F' x t)
  have e : (fun t => ∫ x, ψ (x * (SymmetricComplexGL N).ex Z t) ∂μ) = fun _ => ∫ x, ψ x ∂μ :=
    funext fun t => integral_mul_right_eq_self (μ := μ) ψ _
  have := main.2
  rw [e] at this
  simpa [(SymmetricComplexGL N).toLG.ex_zero] using this.unique (hasDerivAt_const _ _)
end par
variable (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : UnitaryContinuousRep (GC N))
theorem ent_cs (k : SmoothCompactKernels N δ) (p q) : HasCompactSupport fun x => k.1 x p q := k.2.2.comp_left (g := fun M : CochainMatrix N δ => M p q) rfl
theorem ent_c (k : SmoothCompactKernels N δ) (p q) : Continuous fun x => k.1 x p q := (smE k.2.1 p q).cont
theorem ent_int (k : SmoothCompactKernels N δ) (p q) (v : π.E) : Integrable (fun x => k.1 x p q • π.ρ x v) μ :=
  ((ent_c k p q).smul (π.cont v)).integrable_of_hasCompactSupport (ent_cs k p q).smul_right
theorem ibp (Z) (k : SmoothCompactKernels N δ) (p q) {v : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    ∫ x, (rightDerivEnd Z k).1 x p q • π.ρ x v ∂μ = -∫ x, k.1 x p q • π.ρ x ((SymmetricComplexGL N).DL π Z v) ∂μ := by
  have h := integral_rightDeriv_eq_zero₂ (E := π.E) μ (ψ := fun x => k.1 x p q • π.ρ x v)
    (B := fun x => (rightDerivEnd Z k).1 x p q • π.ρ x v + k.1 x p q • π.ρ x ((SymmetricComplexGL N).DL π Z v)) Z
    ((ent_c k p q).smul (π.cont v)) (ent_cs k p q).smul_right
    (((ent_c (rightDerivEnd Z k) p q).smul (π.cont v)).add ((ent_c k p q).smul (π.cont _)))
    ((ent_cs (rightDerivEnd Z k) p q).smul_right.add (ent_cs k p q).smul_right)
    (fun x => by
      have h1 := hdR k.2.1 Z x p q
      have h2 := SmoothVectorEstimates.hD hv Z x
      have := h1.fun_smul h2
      rw [add_comm] at this
      simpa [(SymmetricComplexGL N).toLG.ex_zero, dRo_ap] using this)
  rw [integral_add (ent_int μ π _ p q v) (ent_int μ π k p q _)] at h
  exact eq_neg_of_add_eq_zero_left h
def KernelActionEntry (k : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p : CochainIndex N δ) : π.E := ∫ x, ∑ q, k.1 x p q • π.ρ x (c q) ∂μ
theorem sum_int (k : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) : Integrable (fun x => ∑ q, k.1 x p q • π.ρ x (c q)) μ :=
  integrable_finsetSum _ fun q _ => ent_int μ π k p q _
theorem kernelActionEntry_eq_sum_integral (k : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) : KernelActionEntry μ π k c p = ∑ q, ∫ x, k.1 x p q • π.ρ x (c q) ∂μ :=
  integral_finsetSum _ fun q _ => ent_int μ π k p q _
theorem JJ_rightDerivEnd_eq_neg (Z) (k : SmoothCompactKernels N δ) {c : CochainIndex N δ → π.E} (hc : ∀ q, c q ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (p) :
    KernelActionEntry μ π (rightDerivEnd Z k) c p = -KernelActionEntry μ π k (fun q => (SymmetricComplexGL N).DL π Z (c q)) p := by
  simp only [kernelActionEntry_eq_sum_integral, ibp μ π Z k p _ (hc _), Finset.sum_neg_distrib]
theorem JJ_add_kernel (k k' : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) : KernelActionEntry μ π (k + k') c p = KernelActionEntry μ π k c p + KernelActionEntry μ π k' c p := by
  rw [KernelActionEntry, KernelActionEntry, KernelActionEntry, ← integral_add (sum_int μ π k c p) (sum_int μ π k' c p)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [add_smul, Finset.sum_add_distrib]
theorem JJ_smul_kernel (z : ℂ) (k : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) : KernelActionEntry μ π (z • k) c p = z • KernelActionEntry μ π k c p := by
  rw [KernelActionEntry, KernelActionEntry, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [Finset.smul_sum, smul_smul]
theorem JJ_sum_kernel {J : Type} (s : Finset J) (k : J → SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) :
    KernelActionEntry μ π (∑ j ∈ s, k j) c p = ∑ j ∈ s, KernelActionEntry μ π (k j) c p := by
  classical
  have z : KernelActionEntry μ π (0 : SmoothCompactKernels N δ) c p = 0 := by simp [KernelActionEntry]
  induction s using Finset.induction_on with
  | empty => simp [z]
  | insert j s hj ih => simp [Finset.sum_insert hj, JJ_add_kernel, ih]
theorem JJ_add_vector (k : SmoothCompactKernels N δ) (c c' : CochainIndex N δ → π.E) (p) :
    KernelActionEntry μ π k (fun q => c q + c' q) p = KernelActionEntry μ π k c p + KernelActionEntry μ π k c' p := by
  rw [KernelActionEntry, KernelActionEntry, KernelActionEntry, ← integral_add (sum_int μ π k c p) (sum_int μ π k c' p)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [smul_add, Finset.sum_add_distrib]
theorem JJ_smul_vector (z : ℂ) (k : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) :
    KernelActionEntry μ π k (fun q => z • c q) p = z • KernelActionEntry μ π k c p := by
  rw [KernelActionEntry, KernelActionEntry, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [Finset.smul_sum, smul_comm z]
theorem JJ_sum_vector {J : Type} (s : Finset J) (k : SmoothCompactKernels N δ) (c : J → CochainIndex N δ → π.E) (p) :
    KernelActionEntry μ π k (fun q => ∑ j ∈ s, c j q) p = ∑ j ∈ s, KernelActionEntry μ π k (c j) p := by
  classical
  have z : KernelActionEntry μ π k (fun _ => 0) p = 0 := by simp [KernelActionEntry]
  induction s using Finset.induction_on with
  | empty => simpa using z
  | insert j s hj ih => simp only [Finset.sum_insert hj]; rw [JJ_add_vector, ih]
def Dk' (Z : ComplexSquareMatrix₂ (Fin N)) (k : SmoothCompactKernels N δ) : SmoothCompactKernels N δ := rightDerivEnd ⟨Z, Submodule.mem_top⟩ k
theorem JJ_hp_eq_neg (h : Bool) (a b) (k : SmoothCompactKernels N δ) {c : CochainIndex N δ → π.E} (hc : ∀ q, c q ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (p) :
    KernelActionEntry μ π (hp Dk' h a b k) c p = -KernelActionEntry μ π k (fun q => hp (DLp π) h a b (c q)) p := by
  have e : ∀ M : ComplexSquareMatrix₂ (Fin N), KernelActionEntry μ π (Dk' M k) c p = -KernelActionEntry μ π k (fun q => DLp π M (c q)) p := fun M => JJ_rightDerivEnd_eq_neg μ π _ k hc p
  simp only [hp, JJ_smul_kernel, JJ_add_kernel, e, JJ_smul_vector, JJ_add_vector, smul_neg, smul_add, neg_add]
theorem JJ_foldr_hp (h : Bool) (l : List (Fin N × Fin N)) (k : SmoothCompactKernels N δ) {c : CochainIndex N δ → π.E} (hc : ∀ q, c q ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (p) :
    KernelActionEntry μ π (l.foldr (fun p u => hp Dk' h p.1 p.2 u) k) c p =
      (-1 : ℂ) ^ l.length • KernelActionEntry μ π k (fun q => l.reverse.foldr (fun p u => hp (DLp π) h p.1 p.2 u) (c q)) p := by
  induction l generalizing c with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.reverse_cons, List.foldr_append, List.foldr_nil, List.length_cons]
    rw [JJ_hp_eq_neg μ π h _ _ _ hc, ih fun q => hp_mem π h _ _ (hc q), pow_succ, mul_smul]
    simp
theorem JJ_gel_eq_neg_one_pow_smul (h r : Bool) (n : ℕ) (k : SmoothCompactKernels N δ) {c : CochainIndex N δ → π.E} (hc : ∀ q, c q ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (p) :
    KernelActionEntry μ π (gelfandInvariant₂ Dk' h (!r) n k) c p = (-1 : ℂ) ^ n • KernelActionEntry μ π k (fun q => gelfandInvariant₂ (DLp π) h r n (c q)) p := by
  simp only [gel_eq_sum_foldr, JJ_sum_kernel, JJ_sum_vector, JJ_foldr_hp μ π h _ k hc, Finset.smul_sum]
  have e : ∀ i : Fin n → Fin N, (wl (!r) n i).length = n := fun i => by simp [wl]
  simp only [e]
  have := sum_rev (!r) n (fun l => (-1 : ℂ) ^ n • KernelActionEntry μ π k (fun q => l.foldr (fun p u => hp (DLp π) h p.1 p.2 u) (c q)) p)
  rw [this, Bool.not_not]
end TwistedTraceFormula.GelfandInvariantAction₂
end
end
