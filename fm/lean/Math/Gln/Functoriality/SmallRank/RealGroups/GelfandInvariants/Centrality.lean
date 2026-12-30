import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Smoothing
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerHomotopy
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.CentralResolvent
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂
section alg
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
def sc (A : Matrix ι ι ℂ) : Matrix ι ι R := A.map (algebraMap ℂ R)
theorem sc_mul (A B : Matrix ι ι ℂ) : (sc (A * B) : Matrix ι ι R) = sc A * sc B := Matrix.map_mul
theorem sc_one : (sc (1 : Matrix ι ι ℂ) : Matrix ι ι R) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
def cg (P Q : Matrix ι ι ℂ) (X : Matrix ι ι R) : Matrix ι ι R := sc P * X * sc Q
theorem sc_ent (P Q : Matrix ι ι ℂ) (M : Matrix ι ι R) (a b) :
    cg P Q M a b = ∑ c, ∑ d, (P a c * Q d b) • M c d := by
  simp only [cg, mul_apply, sc, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    mul_smul, smul_comm]
theorem tr_sc (P Q : Matrix ι ι ℂ) (h : Q * P = 1) (X : Matrix ι ι R) : (cg P Q X).trace = X.trace := by
  simp only [trace, diag, sc_ent]
  have e : ∀ c d, ∑ a, (P a c * Q d a) • X c d = (1 : Matrix ι ι ℂ) d c • X c d := fun c d => by
    rw [← Finset.sum_smul, ← h, mul_apply]
    simp only [mul_comm]
  calc ∑ a, ∑ c, ∑ d, (P a c * Q d a) • X c d = ∑ c, ∑ d, ∑ a, (P a c * Q d a) • X c d := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, (1 : Matrix ι ι ℂ) d c • X c d := by simp only [e]
    _ = ∑ c, X c c := by simp [one_apply]
theorem tr_conj (M : Matrix ι ι R) (U : R) (P Q : Matrix ι ι ℂ) (hQ : Q * P = 1)
    (h : ∀ a b, M a b * U = U * cg P Q M a b) (n : ℕ) : (M ^ n).trace * U = U * (M ^ n).trace := by
  have hP : P * Q = 1 := mul_eq_one_comm.1 hQ
  have sQ : (sc Q : Matrix ι ι R) * sc P = 1 := by rw [← sc_mul, hQ, sc_one]
  have sP : (sc P : Matrix ι ι R) * sc Q = 1 := by rw [← sc_mul, hP, sc_one]
  have key : ∀ n a b, (M ^ n) a b * U = U * cg P Q (M ^ n) a b := fun n => by
    induction n with
    | zero =>
      intro a b
      rw [pow_zero, cg, Matrix.mul_one, sP, one_apply]
      split_ifs <;> simp
    | succ n ih =>
      intro a b
      have e : cg P Q (M ^ (n + 1)) = cg P Q (M ^ n) * cg P Q M := by
        rw [pow_succ]
        simp only [cg]
        calc _ = sc P * M ^ n * 1 * M * sc Q := by simp only [Matrix.mul_assoc, Matrix.one_mul]
          _ = _ := by rw [← sQ]; simp only [Matrix.mul_assoc]
      rw [e, pow_succ, mul_apply, mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  calc (M ^ n).trace * U = ∑ a, (M ^ n) a a * U := by simp only [trace, diag, Finset.sum_mul]
    _ = ∑ a, U * cg P Q (M ^ n) a a := Finset.sum_congr rfl fun a _ => key n a a
    _ = U * (cg P Q (M ^ n)).trace := by simp only [trace, diag, Finset.mul_sum]
    _ = U * (M ^ n).trace := by rw [tr_sc P Q hQ]
end alg
end TwistedTraceFormula.BumpSmoothing
end
end
section
open Matrix
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} (π : UnitaryContinuousRep (GC N))
def DerivedRepLinear : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) where
  toFun Z := SmoothVectorEstimates.D (SymmetricComplexGL N) π ⟨Z, Submodule.mem_top⟩
  map_add' X Y := LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨D', B, h1, h2, h3⟩ := jet v.2
    show (SymmetricComplexGL N).DL π ⟨X + Y, _⟩ v.1 = (SymmetricComplexGL N).DL π ⟨X, _⟩ v.1 + (SymmetricComplexGL N).DL π ⟨Y, _⟩ v.1
    rw [h2, h2, h2]; exact map_add D' X Y)
  map_smul' r X := LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨D', B, h1, h2, h3⟩ := jet v.2
    show (SymmetricComplexGL N).DL π ⟨r • X, _⟩ v.1 = r • (SymmetricComplexGL N).DL π ⟨X, _⟩ v.1
    rw [h2, h2]; exact map_smul D' r X)
theorem Fd_coe (Z) (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : (DerivedRepLinear π Z v).1 = DLp π Z v.1 := rfl
theorem Fd_U (g : GC N) (Z : ComplexSquareMatrix₂ (Fin N)) : DerivedRepLinear π Z * smoothVectorAction (SymmetricComplexGL N) π g =
    smoothVectorAction (SymmetricComplexGL N) π g * DerivedRepLinear π (((g⁻¹ : GC N) : ComplexSquareMatrix₂ (Fin N)) * Z * (g : ComplexSquareMatrix₂ (Fin N))) :=
  LinearMap.ext fun v => Subtype.ext (DL_rho_eq_rho_DL_Ad v.2 _ g)
section
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup C] [Module ℂ C]
theorem holV_mul_of_intertwine (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) (U : RR C) (A B : ComplexSquareMatrix₂ ι) (h : ∀ Z, F Z * U = U * F (A * Z * B)) (Z : ComplexSquareMatrix₂ ι) :
    complexLinearPart F Z * U = U * complexLinearPart F (A * Z * B) := by
  show ((1 / 2 : ℂ) • (F Z - Complex.I • F (Complex.I • Z))) * U =
    U * ((1 / 2 : ℂ) • (F (A * Z * B) - Complex.I • F (Complex.I • (A * Z * B))))
  have e : A * (Complex.I • Z) * B = Complex.I • (A * Z * B) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [smul_mul_assoc, sub_mul, smul_mul_assoc, h, h, e, mul_smul_comm, mul_sub, mul_smul_comm]
theorem sing (A B : ComplexSquareMatrix₂ ι) (a b : ι) : A * single a b (1 : ℂ) * B = ∑ c, ∑ d, (A c a * B b d) • single c d (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, single_apply, smul_eq_mul]
  simp [Finset.sum_ite_eq, ite_and]
theorem LL_mul_of_intertwine (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) (U : RR C) (A B : ComplexSquareMatrix₂ ι) (h : ∀ Z, F Z * U = U * F (A * Z * B)) (a b : ι) :
    LL F a b * U = U * cg Aᵀ Bᵀ (LL F) a b := by
  rw [sc_ent]
  show complexLinearPart F _ * U = _
  rw [holV_mul_of_intertwine F U A B h, sing, map_sum]
  simp only [map_sum, map_smul]
  rfl
theorem QQ_mul_of_intertwine (F : ComplexSquareMatrix₂ ι →ₗ[ℝ] RR C) (U : RR C) (A B : ComplexSquareMatrix₂ ι) (h : ∀ Z, F Z * U = U * F (A * Z * B)) (a b : ι) :
    NegTransposeHolomorphicMatrix F a b * U = U * cg B A (NegTransposeHolomorphicMatrix F) a b := by
  have e : NegTransposeHolomorphicMatrix F a b = -LL F b a := rfl
  rw [e, neg_mul, LL_mul_of_intertwine F U A B h, sc_ent, sc_ent, ← mul_neg, Finset.sum_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e2 : NegTransposeHolomorphicMatrix F d c = -LL F c d := rfl
  rw [e2, smul_neg, transpose_apply, transpose_apply, mul_comm]
end
theorem hF_U (h : Bool) (g : GC N) : ∃ A B : ComplexSquareMatrix₂ (Fin N), A * B = 1 ∧ ∀ Z, hF h (DerivedRepLinear π) Z * smoothVectorAction (SymmetricComplexGL N) π g =
    smoothVectorAction (SymmetricComplexGL N) π g * hF h (DerivedRepLinear π) (A * Z * B) := by
  have e : ((g⁻¹ : GC N) : ComplexSquareMatrix₂ (Fin N)) * (g : ComplexSquareMatrix₂ (Fin N)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  cases h
  · refine ⟨cj ((g⁻¹ : GC N) : ComplexSquareMatrix₂ (Fin N)), cj (g : ComplexSquareMatrix₂ (Fin N)), ?_, fun Z => ?_⟩
    · rw [← entrywiseConj_mul, e]; ext i j; simp [entrywiseConj_apply, one_apply]
    · show DerivedRepLinear π (cj Z) * _ = _ * DerivedRepLinear π (cj _)
      rw [Fd_U, entrywiseConj_mul, entrywiseConj_mul, entrywiseConj_entrywiseConj, entrywiseConj_entrywiseConj]
  · exact ⟨_, _, e, Fd_U π g⟩
def gE (h r : Bool) : ℕ → RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)
  | 0 => 1
  | n + 1 => if r then (-1 : ℂ) ^ (n + 1) • (NegTransposeHolomorphicMatrix (hF h (DerivedRepLinear π)) ^ (n + 1)).trace else (LL (hF h (DerivedRepLinear π)) ^ (n + 1)).trace
theorem gE_U (h r : Bool) (k : ℕ) (g : GC N) : gE π h r k * smoothVectorAction (SymmetricComplexGL N) π g = smoothVectorAction (SymmetricComplexGL N) π g * gE π h r k := by
  obtain ⟨A, B, a1, a2⟩ := hF_U π h g
  cases k with
  | zero => simp [gE]
  | succ n =>
    cases r
    · exact tr_conj _ _ Aᵀ Bᵀ (by rw [← transpose_mul, a1, transpose_one]) (LL_mul_of_intertwine _ _ A B a2) _
    · simp only [gE, if_true, smul_mul_assoc, mul_smul_comm]
      rw [tr_conj _ _ B A a1 (QQ_mul_of_intertwine _ _ A B a2)]
theorem fold_coe (h : Bool) (l : List (Fin N × Fin N)) (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    (l.foldr (fun p u => hp (fun Z v => DerivedRepLinear π Z v) h p.1 p.2 u) v).1 = l.foldr (fun p u => hp (DLp π) h p.1 p.2 u) v.1 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    rfl
theorem gE_coe (h r : Bool) (k : ℕ) (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : (gE π h r k v).1 = gelfandInvariant₂ (DLp π) h r k v.1 := by
  have e : gE π h r k v = gelfandInvariant₂ (fun Z v => DerivedRepLinear π Z v) h r k v := by
    cases k with
    | zero => simp [gE, gelfandInvariant₂]
    | succ n =>
      cases r
      · exact (gel_false_eq_trace_LL_pow (DerivedRepLinear π) h n v).symm
      · exact (gel_true_eq_trace_QQ_pow (DerivedRepLinear π) h n v).symm
  rw [e, gel_eq_sum_foldr, gel_eq_sum_foldr, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => fold_coe π h _ v
end TwistedTraceFormula.BumpSmoothing
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (π : UnitaryContinuousRep (GC N))
theorem IsSymmetricCommuting.zero : IsSymmetricCommuting π (0 : Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)) := ⟨fun u v => by simp, fun v g => by simp⟩
variable {π} in
theorem IsSymmetricCommuting.add {Z Z' : Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)} (h : IsSymmetricCommuting π Z) (h' : IsSymmetricCommuting π Z') : IsSymmetricCommuting π (Z + Z') :=
  ⟨fun u v => by
    simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right, h.sym, h'.sym],
   fun v g => by simp only [LinearMap.add_apply, Submodule.coe_add, h.rho, h'.rho, map_add]⟩
variable {π} in
theorem IsSymmetricCommuting.sum {X : Type} (s : Finset X) {f : X → Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)} (h : ∀ i ∈ s, IsSymmetricCommuting π (f i)) :
    IsSymmetricCommuting π (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSymmetricCommuting.zero π
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
variable (a : ℂ) (h : Bool) (k : ℕ)
def shiftedGelfandOperator : RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) := gE π h false k - a • 1
def zD : RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) := ((-1 : ℂ) ^ k) • gE π (!h) true k - (starRingEnd ℂ a) • 1
def shiftedGelfandNormSquare : RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) := zD π a h k * shiftedGelfandOperator π a h k
theorem inner_zP_eq_inner_zD (u v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : ⟪(shiftedGelfandOperator π a h k u).1, v.1⟫_ℂ = ⟪u.1, (zD π a h k v).1⟫_ℂ := by
  have e : ⟪(gE π h false k u).1, v.1⟫_ℂ = (-1 : ℂ) ^ k * ⟪u.1, (gE π (!h) true k v).1⟫_ℂ := by
    rw [gE_coe, gE_coe]; exact zAdj π h false k u.1 v.1 u.2 v.2
  simp only [shiftedGelfandOperator, zD, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, e]
theorem inner_zD_left_eq_inner_zP_right (u v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : ⟪(zD π a h k u).1, v.1⟫_ℂ = ⟪u.1, (shiftedGelfandOperator π a h k v).1⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_zP_eq_inner_zD, inner_conj_symm]
theorem commute_zP_rV (g : GC N) : Commute (shiftedGelfandOperator π a h k) (smoothVectorAction (SymmetricComplexGL N) π g) :=
  Commute.sub_left (gE_U π h false k g) ((Commute.one_left _).smul_left _)
theorem commute_zD_rV (g : GC N) : Commute (zD π a h k) (smoothVectorAction (SymmetricComplexGL N) π g) :=
  Commute.sub_left ((show Commute _ _ from gE_U π (!h) true k g).smul_left _) ((Commute.one_left _).smul_left _)
theorem CZ_zQ : IsSymmetricCommuting π (shiftedGelfandNormSquare π a h k) := ⟨fun u v => by
    show ⟪(zD π a h k (shiftedGelfandOperator π a h k u)).1, v.1⟫_ℂ = ⟪u.1, (zD π a h k (shiftedGelfandOperator π a h k v)).1⟫_ℂ
    rw [inner_zD_left_eq_inner_zP_right, inner_zP_eq_inner_zD],
  fun v g => congrArg Subtype.val (LinearMap.congr_fun ((commute_zD_rV π a h k g).mul_left (commute_zP_rV π a h k g)).eq v)⟩
theorem re_ip_PP_zQ_nonneg (y : Finset (Sy.ιP N) × δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : 0 ≤ (ip y (PP _ _ (shiftedGelfandNormSquare π a h k) y)).re := by
  rw [ip_eq_sum_inner, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [PP_apply₂]
  have e : ⟪y p, shiftedGelfandNormSquare π a h k (y p)⟫_ℂ = ⟪(shiftedGelfandOperator π a h k (y p)).1, (shiftedGelfandOperator π a h k (y p)).1⟫_ℂ :=
    (inner_zP_eq_inner_zD π a h k (y p) (shiftedGelfandOperator π a h k (y p))).symm
  rw [e]
  exact inner_self_nonneg (𝕜 := ℂ)
def tY : RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :=
  tv w π + ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), shiftedGelfandNormSquare π (cW w h false k) h k
theorem CZ_tY : IsSymmetricCommuting π (tY w π) := (CZ_tv w π).add (IsSymmetricCommuting.sum _ fun h _ => IsSymmetricCommuting.sum _ fun k _ => CZ_zQ π _ h k)
theorem sum_norm_sq_le_re_ip_tY (y : Finset (Sy.ιP N) × δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (hy : y ∈ SmoothInvariantCochains π w) :
    ∑ p, ‖y p‖ ^ 2 ≤ (ip y (PP _ _ (tY w π) y)).re := by
  have e : ip y (PP _ _ (tY w π) y) = ip y (PP _ _ (tv w π) y) +
      ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), ip y (PP _ _ (shiftedGelfandNormSquare π (cW w h false k) h k) y) := by
    simp only [tY, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  rw [e, Complex.add_re, Complex.re_sum]
  have : 0 ≤ ∑ h : Bool, (∑ k ∈ Finset.range (N + 1), ip y (PP _ _ (shiftedGelfandNormSquare π (cW w h false k) h k) y)).re :=
    Finset.sum_nonneg fun h _ => by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun k _ => re_ip_PP_zQ_nonneg π _ h k y
  linarith [sum_norm_sq_le_re_ip_tv w π y hy]
theorem zz_apply_eq_zQ (c : CH π δ) (hc : c ∈ smD δ π) (h : Bool) (k : ℕ) (p) :
    centralSquareOperator w π h k c p = (shiftedGelfandNormSquare π (cW w h false k) h k ⟨c p, hc p⟩).1 := by
  set v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := ⟨c p, hc p⟩ with hv
  have e1 : zC (δ := δ) π h false k c p = (gE π h false k v).1 := (gE_coe π h false k v).symm
  have e2 : zC (δ := δ) π (!h) true k c p = (gE π (!h) true k v).1 := (gE_coe π (!h) true k v).symm
  have e3 : zC (δ := δ) π (!h) true k (zC π h false k c) p = (gE π (!h) true k (gE π h false k v)).1 := by
    rw [gE_coe, ← e1]; rfl
  show ((-1 : ℂ) ^ k • zC (δ := δ) π (!h) true k (zC π h false k c) p - (starRingEnd ℂ (cW w h false k)) • zC (δ := δ) π h false k c p -
    (cW w h false k) • ((-1 : ℂ) ^ k • zC (δ := δ) π (!h) true k c p) + ((starRingEnd ℂ (cW w h false k)) * cW w h false k) • c p) = _
  rw [e1, e2, e3]
  simp only [shiftedGelfandNormSquare, zD, shiftedGelfandOperator, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
    Submodule.coe_sub, Submodule.coe_smul]
  show _ = _ - _
  module
theorem TT_Y (c : DD w π) : TT w π (tY w π) c = c.1 + Yop w π c.1 := by
  ext p
  have h1 := congrArg (fun x : CH π δ => x p) (TT_lap w π c)
  have h2 : (TT w π (tY w π) c) p = (TT w π (tv w π) c) p + ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), centralSquareOperator w π h k c.1 p := by
    simp only [zz_apply_eq_zQ w π c.1 c.2.2, TT_ap, tY, LinearMap.add_apply, LinearMap.sum_apply, Submodule.coe_add, Submodule.coe_sum]
  rw [h2]
  simp only at h1
  rw [h1]
  simp [Yop, add_assoc]
theorem Y_mem (c : DD w π) : Yop w π c.1 ∈ DD w π := by
  have := (DD w π).sub_mem (InvariantCochainOperator π (CZ_tY w π) c).2 c.2
  have e : (InvariantCochainOperator π (CZ_tY w π) c).1 - c.1 = Yop w π c.1 := by
    show TT w π (tY w π) c - c.1 = _
    rw [TT_Y]; abel
  rwa [e] at this
theorem Yop_iterate_mem_DD (c : DD w π) (j : ℕ) : (Yop w π)^[j] c.1 ∈ DD w π := by
  induction j with
  | zero => exact c.2
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact Y_mem w π ⟨_, ih⟩
end TwistedTraceFormula.BumpSmoothing
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates BumpSmoothing
theorem resYEx : ∀ N, TwistedTraceFormula.ResYEx (N := N) := fun N δ _ _ w μ hμ π => by
  have := gc_right μ
  obtain ⟨R, a1, a2, a3, a4, a5, a6, a7⟩ := res_gen π μ (CZ_tY w π) (sum_norm_sq_le_re_ip_tY w π)
  exact ⟨R, { sa := a1, nonneg := a2, le_one := a3, inv := fun c _ => a4 c, perp := a5
              res := fun c hc hs => by
                have := a6 ⟨c, hc, hs 0 (Nat.zero_le _)⟩
                rwa [TT_Y] at this
              comm := a7
              dn := fun v hv ho => segal w (CZ_tY w π) μ (sum_norm_sq_le_re_ip_tY w π) hv fun c => by
                rw [TT_Y]
                exact ho c.1 c.2.1 fun j _ => (Yop_iterate_mem_DD w π c j).2 }⟩
end TwistedTraceFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
open UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {C : Type} [AddCommGroup C] [Module ℂ C]
theorem tr_indep {J₁ J₂ M : Type} [Fintype J₁] [Fintype J₂] [AddCommGroup M] [Module ℝ M]
    (Ψ : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] M) (e : J₁ → ComplexSquareMatrix₂ (Fin N)) (f : J₂ → ComplexSquareMatrix₂ (Fin N))
    (he : ∀ Z, Z = ∑ j, ip (e j) Z • e j) (hf : ∀ Z, Z = ∑ j, ip (f j) Z • f j) :
    ∑ j, Ψ (e j) (e j) = ∑ j, Ψ (f j) (f j) := by
  calc ∑ j, Ψ (e j) (e j) = ∑ j, ∑ l, ip (f l) (e j) • Ψ (f l) (e j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := congrArg (fun Z => Ψ Z (e j)) (hf (e j))
        simpa [map_sum, LinearMap.sum_apply] using this
    _ = ∑ l, ∑ j, ip (e j) (f l) • Ψ (f l) (e j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [realTraceInner_comm]
    _ = ∑ l, Ψ (f l) (f l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have := congrArg (Ψ (f l)) (he (f l))
        simp only [map_sum, map_smul] at this
        exact this.symm
theorem ip_eq_zero_of_hermitian_of_skewHermitian {Y X : ComplexSquareMatrix₂ (Fin N)} (hY : Yᴴ = Y) (hX : Xᴴ = -X) : ip Y X = 0 := by
  have e : star (Y * X).trace = -(Y * X).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hY, hX, neg_mul, trace_neg, trace_mul_comm]
  have := congrArg Complex.re e
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  rw [ip, hY]; linarith
theorem exp_e (Z : ComplexSquareMatrix₂ (Fin N)) : Z = ∑ j : ιP N ⊕ ιK N, ip (Sum.elim HermitianBasisMatrix₂ SkewHermitianBasisMatrix j) Z • Sum.elim HermitianBasisMatrix₂ SkewHermitianBasisMatrix j := by
  set Zh : ComplexSquareMatrix₂ (Fin N) := (1 / 2 : ℝ) • (Z + Zᴴ) with hZh
  set Zs : ComplexSquareMatrix₂ (Fin N) := (1 / 2 : ℝ) • (Z - Zᴴ) with hZs
  have hh : Zhᴴ = Zh := by simp [hZh, conjTranspose_smul, add_comm]
  have hs : Zsᴴ = -Zs := by simp [hZs, conjTranspose_smul, smul_sub]
  have hZ : Z = Zh + Zs := by
    rw [hZh, hZs, ← smul_add]; simp only [add_add_sub_cancel, ← two_smul ℝ Z, smul_smul]; norm_num
  have e1 : ∀ i, ip (HermitianBasisMatrix₂ i) Z = ip (HermitianBasisMatrix₂ i) Zh := fun i => by
    conv_lhs => rw [hZ]
    rw [realTraceInner_add_right, ip_eq_zero_of_hermitian_of_skewHermitian (hermitian_conjTranspose_Yv i) hs, add_zero]
  have e2 : ∀ a, ip (SkewHermitianBasisMatrix a) Z = ip (SkewHermitianBasisMatrix a) Zs := fun a => by
    conv_lhs => rw [hZ]
    rw [realTraceInner_add_right, realTraceInner_comm (SkewHermitianBasisMatrix a) Zh, ip_eq_zero_of_hermitian_of_skewHermitian hh (conjTranspose_Xv_eq_neg a), zero_add]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, e1, e2]
  rw [sum_ip_smul_Yv_of_hermitian hh, sum_ip_smul_Xv_of_skewHermitian hs]; exact hZ
def fE : Fin N × Fin N × Bool → ComplexSquareMatrix₂ (Fin N) := fun p => if p.2.2 then Complex.I • Eab p.1 p.2.1 else Eab p.1 p.2.1
theorem tr_s (a b : Fin N) (c : ℂ) (Z : ComplexSquareMatrix₂ (Fin N)) : (Matrix.single b a c * Z).trace = c * Z a b := by
  simp [trace, mul_apply, single_apply, ite_and, Finset.sum_ite_eq]
theorem ip_Eab_eq_re (a b : Fin N) (Z : ComplexSquareMatrix₂ (Fin N)) : ip (Eab a b) Z = (Z a b).re := by
  have : (Eab a b)ᴴ = Matrix.single b a 1 := by simp [Eab, conjTranspose_single]
  rw [ip, this, tr_s]; simp
theorem ip_I_smul_Eab_eq_im (a b : Fin N) (Z : ComplexSquareMatrix₂ (Fin N)) : ip (Complex.I • Eab a b) Z = (Z a b).im := by
  have : (Complex.I • Eab a b)ᴴ = Matrix.single b a (-Complex.I) := by
    ext i j; simp [Eab, single_apply, conjTranspose_apply]; split_ifs <;> simp_all
  rw [ip, this, tr_s]; simp
theorem exp_f (Z : ComplexSquareMatrix₂ (Fin N)) : Z = ∑ j, ip (fE j) Z • fE j := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fE, if_true, Bool.false_eq_true, if_false, ip_Eab_eq_re, ip_I_smul_Eab_eq_im]
  conv_lhs => rw [matrix_eq_sum_single Z]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ext i j
  simp only [Eab, Matrix.add_apply, Matrix.smul_apply, single_apply]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp [mul_comm Complex.I]
    rw [add_comm]; exact (Complex.re_add_im _).symm
  · simp [h]
def ConjTransposeBilinear (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C) : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C :=
  LinearMap.mk₂ ℝ (fun Z Z' => F Z * F Z'ᴴ) (fun _ _ _ => by simp [add_mul])
    (fun c _ _ => by simp) (fun _ _ _ => by simp [conjTranspose_add, mul_add])
    (fun c _ _ => by simp [conjTranspose_smul])
theorem casimir_eq_sum_matrixUnits (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C) : ∑ i, F (HermitianBasisMatrix₂ i) * F (HermitianBasisMatrix₂ i) - ∑ a, F (SkewHermitianBasisMatrix a) * F (SkewHermitianBasisMatrix a) =
    ∑ a, ∑ b, (F (Eab a b) * F (Eab b a) - F (Complex.I • Eab a b) * F (Complex.I • Eab b a)) := by
  have h := tr_indep (ConjTransposeBilinear F) _ fE exp_e exp_f
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fE, if_true, Bool.false_eq_true, if_false, Sum.elim_inl, Sum.elim_inr] at h
  have e1 : ∀ i, ConjTransposeBilinear F (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ i) = F (HermitianBasisMatrix₂ i) * F (HermitianBasisMatrix₂ i) := fun i => by
    show F _ * F (HermitianBasisMatrix₂ i)ᴴ = _; rw [hermitian_conjTranspose_Yv]
  have e2 : ∀ a, ConjTransposeBilinear F (SkewHermitianBasisMatrix a) (SkewHermitianBasisMatrix a) = -(F (SkewHermitianBasisMatrix a) * F (SkewHermitianBasisMatrix a)) := fun a => by
    show F _ * F (SkewHermitianBasisMatrix a)ᴴ = _; rw [conjTranspose_Xv_eq_neg, map_neg, mul_neg]
  have e3 : ∀ a b : Fin N, ConjTransposeBilinear F (Eab a b) (Eab a b) = F (Eab a b) * F (Eab b a) := fun a b => by
    show F _ * F (Eab a b)ᴴ = _
    congr 2; simp [Eab, conjTranspose_single]
  have e4 : ∀ a b : Fin N, ConjTransposeBilinear F (Complex.I • Eab a b) (Complex.I • Eab a b) = -(F (Complex.I • Eab a b) * F (Complex.I • Eab b a)) := fun a b => by
    show F _ * F (Complex.I • Eab a b)ᴴ = _
    have : (Complex.I • Eab a b)ᴴ = -(Complex.I • Eab b a) := by
      ext i j; simp [Eab, single_apply, conjTranspose_apply]; split_ifs <;> simp_all
    rw [this, map_neg, mul_neg]
  simp only [e1, e2, e3, e4, Finset.sum_neg_distrib] at h
  rw [sub_eq_add_neg, h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  abel
theorem gelfandInvariant_two (D : ComplexSquareMatrix₂ (Fin N) → C → C) (h : Bool) (v : C) :
    gelfandInvariant₂ D h false 2 v = ∑ a, ∑ b, hp D h a b (hp D h b a v) := by
  rw [gelfandInvariant₂, ← (finTwoArrowEquiv (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have r0 : finRotate 2 0 = 1 := rfl
  have r1 : finRotate 2 1 = 0 := rfl
  simp [List.ofFn_succ, r0, r1, finTwoArrowEquiv]
theorem casimir_eq_two_smul_gelfand_add (F : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR C) (v : C) :
    (∑ i, F (HermitianBasisMatrix₂ i) * F (HermitianBasisMatrix₂ i) - ∑ a, F (SkewHermitianBasisMatrix a) * F (SkewHermitianBasisMatrix a)) v =
      (2 : ℂ) • (gelfandInvariant₂ (fun Z v => F Z v) true false 2 v + gelfandInvariant₂ (fun Z v => F Z v) false false 2 v) := by
  rw [casimir_eq_sum_matrixUnits, gelfandInvariant_two, gelfandInvariant_two, ← Finset.sum_add_distrib, Finset.smul_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hp, if_true, Bool.false_eq_true, if_false, LinearMap.sub_apply, Module.End.mul_apply, map_add, map_smul, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
