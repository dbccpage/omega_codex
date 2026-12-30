import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CoefficientSystem
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.InductionStep
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
section
open Matrix Complex Module
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open UnitaryBaseChange.Sy
variable {n d : ℕ}
theorem tr_self {Y H : Matrix (Fin n) (Fin n) ℂ} (h : (Yᴴ = Y ∧ Hᴴ = H) ∨ (Yᴴ = -Y ∧ Hᴴ = -H)) :
    ((Y * H).trace).im = 0 := by
  have c : star (Y * H).trace = (Y * H).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul]
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, trace_mul_comm]
    · rw [a, b, neg_mul_neg, trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 c
theorem tr_herm {Y H : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ = Y) (hH : Hᴴ = H) : (Y * H).trace = ((ip Y H : ℝ) : ℂ) := by
  rw [ip_eq_re_trace_of_hermitian hY]
  exact Complex.ext rfl (by simpa using tr_self (.inl ⟨hY, hH⟩))
theorem tr_skew {X S : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) (hS : Sᴴ = -S) : (X * S).trace = -((ip X S : ℝ) : ℂ) := by
  rw [ip_eq_neg_re_trace_of_skewHermitian hX]
  refine Complex.ext (by simp) (by simpa using tr_self (.inr ⟨hX, hS⟩))
theorem part (Z : Matrix (Fin n) (Fin n) ℂ) : ∃ H₁ H₂ : Matrix (Fin n) (Fin n) ℂ, H₁ᴴ = H₁ ∧ H₂ᴴ = H₂ ∧ Z = H₁ + I • H₂ := by
  refine ⟨(1 / 2 : ℂ) • (Z + Zᴴ), (-I / 2 : ℂ) • (Z - Zᴴ), ?_, ?_, ?_⟩
  · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]; simp
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    simp only [star_div₀, star_neg, Complex.star_def, conj_I, neg_neg, map_ofNat]
    rw [show (I / 2 : ℂ) = (-I / 2) * (-1) by ring, mul_smul]
    simp
  · match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_mul_I | linear_combination (-1 / 2 : ℂ) * I_mul_I
theorem Y_sum (Z : Matrix (Fin n) (Fin n) ℂ) : ∑ i, (HermitianBasisMatrix₂ i * Z).trace • HermitianBasisMatrix₂ i = Z := by
  obtain ⟨H₁, H₂, h1, h2, rfl⟩ := part Z
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, add_smul, Finset.sum_add_distrib, smul_eq_mul, mul_smul,
    tr_herm (hermitian_conjTranspose_Yv _) h1, tr_herm (hermitian_conjTranspose_Yv _) h2, ← Finset.smul_sum, Complex.coe_smul, sum_ip_smul_Yv_of_hermitian h1, sum_ip_smul_Yv_of_hermitian h2]
theorem X_sum (Z : Matrix (Fin n) (Fin n) ℂ) : ∑ a, (SkewHermitianBasisMatrix a * Z).trace • SkewHermitianBasisMatrix a = -Z := by
  obtain ⟨H₁, H₂, h1, h2, rfl⟩ := part Z
  have s1 : (I • H₂)ᴴ = -(I • H₂) := by rw [conjTranspose_smul, h2]; simp
  have s2 : (I • H₁)ᴴ = -(I • H₁) := by rw [conjTranspose_smul, h1]; simp
  have e : H₁ + I • H₂ = (-I) • (I • H₁) + I • H₂ := by
    rw [smul_smul, show -I * I = 1 by linear_combination -I_mul_I, one_smul]
  rw [e]
  generalize I • H₁ = S₂ at s2
  generalize I • H₂ = S₁ at s1
  have hsk : ∀ S : Matrix (Fin n) (Fin n) ℂ, Sᴴ = -S → ∑ a, (SkewHermitianBasisMatrix a * S).trace • SkewHermitianBasisMatrix a = -S := fun S h => by
    simp only [tr_skew (conjTranspose_Xv_eq_neg _) h, neg_smul, Finset.sum_neg_distrib, Complex.coe_smul, sum_ip_smul_Xv_of_skewHermitian h]
  have t : ∀ a, (SkewHermitianBasisMatrix a * ((-I) • S₂ + S₁)).trace • SkewHermitianBasisMatrix a = (-I) • ((SkewHermitianBasisMatrix a * S₂).trace • SkewHermitianBasisMatrix a) + (SkewHermitianBasisMatrix a * S₁).trace • SkewHermitianBasisMatrix a := fun a => by
    rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, add_smul, mul_smul]
  simp only [t, Finset.sum_add_distrib, ← Finset.smul_sum, hsk _ s1, hsk _ s2]
  module
theorem tr_s (Z : Matrix (Fin n) (Fin n) ℂ) (a b) : (Z * single a b (1 : ℂ)).trace = Z b a := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, single_apply, ite_and]
section cas
variable {R : Type} [Ring R] [Algebra ℂ R] (L₁ L₂ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] R)
theorem L_sum (Y : Matrix (Fin n) (Fin n) ℂ) : L₂ Y = ∑ c, ∑ e, Y c e • L₂ (single c e 1) := by
  conv_lhs => rw [matrix_eq_sum_single Y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  rw [← map_smul]; congr 1; simp
theorem sum_Yv_casimir_tensor : ∑ i, L₁ (HermitianBasisMatrix₂ i) * L₂ (HermitianBasisMatrix₂ i) = ∑ c, ∑ e, L₁ (single e c 1) * L₂ (single c e 1) := by
  have : ∀ c e, L₁ (single e c 1) = ∑ i, (HermitianBasisMatrix₂ i c e) • L₁ (HermitianBasisMatrix₂ i) := fun c e => by
    conv_lhs => rw [← Y_sum (single e c 1)]
    simp only [map_sum, map_smul, tr_s]
  simp only [this, Finset.sum_mul, smul_mul_assoc]
  conv_lhs => enter [2, i]; rw [L_sum L₂ (HermitianBasisMatrix₂ i), Finset.mul_sum]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
theorem sum_Xv_casimir_tensor : ∑ a, L₁ (SkewHermitianBasisMatrix a) * L₂ (SkewHermitianBasisMatrix a) = -∑ c, ∑ e, L₁ (single e c 1) * L₂ (single c e 1) := by
  have : ∀ c e, L₁ (single e c 1) = -∑ a, (SkewHermitianBasisMatrix a c e) • L₁ (SkewHermitianBasisMatrix a) := fun c e => by
    have q := X_sum (single e c 1)
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at q
    conv_lhs => rw [q]
    simp only [map_neg, map_sum, map_smul, tr_s]
  simp only [this, Finset.sum_mul, smul_mul_assoc, neg_mul, Finset.sum_neg_distrib, neg_neg]
  conv_lhs => enter [2, i]; rw [L_sum L₂ (SkewHermitianBasisMatrix i), Finset.mul_sum]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
end cas
def Sw (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := of fun p q => if p = q.swap then 1 else 0
theorem tensorSwapMatrix_mul_apply (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p q) : (Sw d * M) p q = M p.swap q := by
  simp only [Sw, Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p.swap (fun b _ hb => if_neg fun e => hb (by rw [e, Prod.swap_swap])) (fun h => absurd (Finset.mem_univ _) h),
    if_pos (Prod.swap_swap p).symm]
theorem mul_tensorSwapMatrix_apply (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p q) : (M * Sw d) p q = M p q.swap := by
  simp only [Sw, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero]
  simp
theorem Sw_mul_self : Sw d * Sw d = 1 := by
  ext p q
  rw [tensorSwapMatrix_mul_apply]
  simp [Sw, Matrix.one_apply, Prod.swap_eq_iff_eq_swap, eq_comm]
theorem Sw_mul_kronecker (A B : Matrix (Fin d) (Fin d) ℂ) : Sw d * (A ⊗ₖ B) = (B ⊗ₖ A) * Sw d := by
  ext p q
  rw [tensorSwapMatrix_mul_apply, mul_tensorSwapMatrix_apply]
  simp [kroneckerMap_apply, mul_comm]
theorem trace_Sw_mul_kronecker (A B : Matrix (Fin d) (Fin d) ℂ) : (Sw d * (A ⊗ₖ B)).trace = (A * B).trace := by
  have : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by simp [Matrix.trace, Matrix.mul_apply]
  rw [this]
  simp only [Matrix.trace, Matrix.diag, tensorSwapMatrix_mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Prod.swap]
  rw [Finset.sum_comm]
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange.Sy
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem loc_ext {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {f : A → ℂ} {U : Set A} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : A} (hx : x ∈ U) : ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, f y = F y := by
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hU x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => (b y : ℂ) * f y, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp y b.contDiffAt).mul
        ((hf.contDiffAt (hU.mem_nhds hy)))).of_le (by simp)
    · have : y ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro q
        exact hy (hr (Metric.closedBall_subset_ball (by show r / 2 < r; linarith) q))
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with z hz
      simp [hz]
  · filter_upwards [Metric.ball_mem_nhds x (show 0 < r / 4 by positivity)] with y hy
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]; simp
def matrixEntriesCLM : M n →L[ℝ] (Fin n → Fin n → ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun X a b => X a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
theorem matrixEntriesCLM_apply (X : M n) : matrixEntriesCLM X = fun a b => X a b := rfl
theorem exists_contDiffOn_alg_entry (h : Alg ξ) (i j) : ∃ F : M n → ℂ, ContDiffOn ℝ ∞ F {X | IsUnit X} ∧ (∀ g, ξ g i j = F g.val) ∧
    ∀ g, ξ (cartanInvolutionGL g) i j = F ((Ring.inverse g.val)ᴴ) := by
  obtain ⟨R, r1, r2⟩ := h.R
  refine ⟨fun X => R i j (matrixEntriesCLM X), ((r1 i j).restrict_scalars ℝ).comp matrixEntriesCLM.contDiff.contDiffOn fun X hX => ?_, fun g => r2 g i j, fun g => ?_⟩
  · exact ((Matrix.isUnit_iff_isUnit_det X).1 hX).ne_zero
  · rw [r2, Ring.inverse_unit]; rfl
theorem contDiffOn_inverse_conjTranspose : ContDiffOn ℝ ∞ (fun X : M n => (Ring.inverse X)ᴴ) {X | IsUnit X} := fun X hX => by
  obtain ⟨u, rfl⟩ := hX
  exact ((conjTransposeRealCLM n).contDiff.contDiffAt.comp _ (contDiffAt_ringInverse ℝ u)).contDiffWithinAt
theorem inv_unit {X : M n} (h : IsUnit X) : IsUnit ((Ring.inverse X)ᴴ) := by
  obtain ⟨u, rfl⟩ := h
  rw [Ring.inverse_unit]
  exact ((cartanInvolutionGL u).isUnit)
def TensorWithCartanTwist (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) : GL (Fin n) ℂ →* Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ where
  toFun g := ξ g ⊗ₖ ξ (cartanInvolutionGL g)
  map_one' := by
    rw [show cartanInvolutionGL (1 : GL (Fin n) ℂ) = 1 from map_one (thetaE n)]; simp
  map_mul' x y := by rw [cTu_mul, map_mul, map_mul, mul_kronecker_mul]
theorem Wm_eq_kronecker (g) : TensorWithCartanTwist ξ g = ξ g ⊗ₖ ξ (cartanInvolutionGL g) := rfl
theorem exists_contDiff_eventually_eq_Wm (h : Alg ξ) (p q) (x : GL (Fin n) ℂ) : ∃ F : M n → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, TensorWithCartanTwist ξ y p q = F ((complexGLSymmetricSpace n).r y) := by
  obtain ⟨F₁, a1, a2, -⟩ := exists_contDiffOn_alg_entry h p.1 q.1
  obtain ⟨F₂, b1, -, b2⟩ := exists_contDiffOn_alg_entry h p.2 q.2
  have op : IsOpen {X : M n | IsUnit X} := Units.isOpen
  obtain ⟨F, f1, f2⟩ := loc_ext op (f := fun X => F₁ X * F₂ ((Ring.inverse X)ᴴ))
    (a1.mul (b1.comp contDiffOn_inverse_conjTranspose fun X hX => inv_unit hX)) (x := x.val) x.isUnit
  refine ⟨F, f1, ?_⟩
  have c : Filter.Tendsto (complexGLSymmetricSpace n).r (𝓝 x) (𝓝 x.val) := ((complexGLSymmetricSpace n).emb.continuous).tendsto x
  filter_upwards [c.eventually f2] with y hy
  rw [← hy]
  show (ξ y ⊗ₖ ξ (cartanInvolutionGL y)) p q = F₁ y.val * F₂ _
  rw [kroneckerMap_apply, a2, b2]
  rfl
def dWm (h : Alg ξ) : M n →ₗ[ℝ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ where
  toFun Z := dX ξ Z ⊗ₖ 1 + 1 ⊗ₖ dX ξ (-Zᴴ)
  map_add' X Y := by
    obtain ⟨L, hL⟩ := h.lin
    simp only [← hL, conjTranspose_add, neg_add, map_add, add_kronecker, kronecker_add]
    abel
  map_smul' r X := by
    obtain ⟨L, hL⟩ := h.lin
    have : -(r • X)ᴴ = (r : ℂ) • (-Xᴴ) := by simp [conjTranspose_smul]
    rw [this, show r • X = (r : ℂ) • X by simp, dX_smul h, dX_smul h, smul_kronecker, kronecker_smul, RingHom.id_apply, smul_add]
    simp
theorem dWm_ap (h : Alg ξ) (Z) : dWm h Z = dX ξ Z ⊗ₖ 1 + 1 ⊗ₖ dX ξ (-Zᴴ) := rfl
theorem coef (h : Alg ξ) : IsCoef ξ (dWm h) := fun Z p q => by
  have a := (h.has Z p.1 q.1).mul (h.has (-Zᴴ) p.2 q.2)
  refine (a.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [kroneckerMap_apply, cartanInvolutionGL_expG]; rfl
  · simp [dWm_ap, expG_zero, Matrix.add_apply, kroneckerMap_apply, add_comm]
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange.Sy
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin n → ℤ}
theorem hwA (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : Alg ξ := h.1
def k1L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ where
  toFun x := x ⊗ₖ 1
  map_add' x y := add_kronecker _ _ _
  map_smul' c x := smul_kronecker _ _ _
def oneKroneckerLinearMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ where
  toFun x := 1 ⊗ₖ x
  map_add' x y := kronecker_add _ _ _
  map_smul' c x := kronecker_smul _ _ _
theorem k21 (x y : Matrix (Fin d) (Fin d) ℂ) : oneKroneckerLinearMap y * k1L x = k1L x * oneKroneckerLinearMap y := by
  show (1 ⊗ₖ y) * (x ⊗ₖ 1) = (x ⊗ₖ 1) * (1 ⊗ₖ y)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
theorem k11 (x y : Matrix (Fin d) (Fin d) ℂ) : k1L x * k1L y = k1L (x * y) := by
  show (x ⊗ₖ 1) * (y ⊗ₖ 1) = (x * y) ⊗ₖ 1
  rw [← mul_kronecker_mul]; simp
theorem k22 (x y : Matrix (Fin d) (Fin d) ℂ) : oneKroneckerLinearMap x * oneKroneckerLinearMap y = oneKroneckerLinearMap (x * y) := by
  show (1 ⊗ₖ x) * (1 ⊗ₖ y) = 1 ⊗ₖ (x * y)
  rw [← mul_kronecker_mul]; simp
theorem tr2 (F : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ)) : (F ^ 2).trace = ∑ c, ∑ e, F e c * F c e := by
  simp [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply]
  exact Finset.sum_comm
def casimirEigenvalue (a : Fin n → ℤ) : ℂ := 4 * UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) 2
theorem casimirEigenvalue_real (a : Fin n → ℤ) : (((casimirEigenvalue a).re : ℝ) : ℂ) = casimirEigenvalue a := by
  have e : (fun i => (a i : ℂ) + rhoB n i) = fun i => (((a i : ℝ) + (((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) : ℝ) : ℂ) := funext fun i => by
    simp only [rhoB]; push_cast; ring
  have := UnitaryWhittaker.conj_pp_of_real (fun i : Fin n => (a i : ℝ) + (((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ))) 2
  rw [← e] at this
  refine Complex.ext (by simp) ?_
  have q := Complex.conj_eq_iff_im.1 this
  simp [casimirEigenvalue, q]
theorem casimir_dWm_eq_casimirEigenvalue (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∑ i, dWm (hwA h) (HermitianBasisMatrix₂ i) * dWm (hwA h) (HermitianBasisMatrix₂ i) - ∑ b, dWm (hwA h) (SkewHermitianBasisMatrix b) * dWm (hwA h) (SkewHermitianBasisMatrix b) = casimirEigenvalue a • 1 := by
  have hA : Alg ξ := h.1
  obtain ⟨L, hL⟩ := hA.lin
  let A := k1L ∘ₗ L
  let B := oneKroneckerLinearMap ∘ₗ L
  have eY : ∀ i, dWm hA (HermitianBasisMatrix₂ i) = A (HermitianBasisMatrix₂ i) - B (HermitianBasisMatrix₂ i) := fun i => by
    rw [dWm_ap, hermitian_conjTranspose_Yv, dX_map_neg hA, ← hL]
    show L _ ⊗ₖ 1 + 1 ⊗ₖ (-L _) = L _ ⊗ₖ 1 - 1 ⊗ₖ L _
    rw [sub_eq_add_neg]; congr 1
    exact (map_neg oneKroneckerLinearMap _)
  have eX : ∀ b, dWm hA (SkewHermitianBasisMatrix b) = A (SkewHermitianBasisMatrix b) + B (SkewHermitianBasisMatrix b) := fun b => by
    rw [dWm_ap, conjTranspose_Xv_eq_neg, neg_neg, ← hL]; rfl
  have ba : ∀ Z Z', B Z * A Z' = A Z' * B Z := fun Z Z' => k21 _ _
  have sq : ∀ Z, (A Z - B Z) * (A Z - B Z) = A Z * A Z + B Z * B Z - (2 : ℂ) • (A Z * B Z) := fun Z => by
    rw [sub_mul, mul_sub, mul_sub, ba]
    rw [two_smul]; abel
  have sq' : ∀ Z, (A Z + B Z) * (A Z + B Z) = A Z * A Z + B Z * B Z + (2 : ℂ) • (A Z * B Z) := fun Z => by
    rw [add_mul, mul_add, mul_add, ba]
    rw [two_smul]; abel
  simp only [eY, eX, sq, sq', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, sum_Yv_casimir_tensor, sum_Xv_casimir_tensor]
  have v := val_self h 2
  rw [tr2] at v
  have t1 : ∑ c, ∑ e, A (single e c 1) * A (single c e 1) = UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) 2 • 1 := by
    have := congrArg k1L v
    simp only [map_sum, map_smul] at this
    simp only [LinearMap.comp_apply, A, k11, hL]
    refine this.trans ?_
    congr 1; simp [k1L]
  have t2 : ∑ c, ∑ e, B (single e c 1) * B (single c e 1) = UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) 2 • 1 := by
    have := congrArg oneKroneckerLinearMap v
    simp only [map_sum, map_smul] at this
    simp only [LinearMap.comp_apply, B, k22, hL]
    refine this.trans ?_
    congr 1; simp [oneKroneckerLinearMap]
  rw [t1, t2, casimirEigenvalue]
  simp only [Finset.sum_neg_distrib, smul_neg]
  module
def cfU (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) : (complexGLSymmetricSpace n).CoefficientSystem (Fin d × Fin d) where
  W := TensorWithCartanTwist ξ
  sm p q x := exists_contDiff_eventually_eq_Wm (hwA h) p q x
  dW Z := dWm (hwA h) Z.1
  hasDerivAtCoefficient Z p q := coef (hwA h) Z.1 p q
  herm i := by
    show (dWm (hwA h) (HermitianBasisMatrix₂ i))ᴴ = dWm (hwA h) (HermitianBasisMatrix₂ i)
    rw [dWm_ap, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_dX (hwA h) hu, conjTranspose_dX (hwA h) hu, conjTranspose_neg,
      hermitian_conjTranspose_Yv]
    simp [conjTranspose_one, hermitian_conjTranspose_Yv]
  unit k hk := by
    show (TensorWithCartanTwist ξ k)ᴴ * TensorWithCartanTwist ξ k = 1
    have e : cartanInvolutionGL k = k := cTu_K hk
    rw [Wm_eq_kronecker, e, conjTranspose_kronecker, ← mul_kronecker_mul, hu k hk]
    simp
  cas := (casimirEigenvalue a).re
  casimirEq := by
    rw [casimirEigenvalue_real]
    exact casimir_dWm_eq_casimirEigenvalue h
  I := Sw d
  I_eq x := by
    show Sw d * TensorWithCartanTwist ξ x = TensorWithCartanTwist ξ (cartanInvolutionGL x) * Sw d
    rw [Wm_eq_kronecker, Wm_eq_kronecker, Sw_mul_kronecker, cTu_cTu]
def xiU (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ := (uni h).choose
theorem isHW_xiU (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : DefiniteUnitaryGroup.IsHighestWeightRep a (xiU h) := (uni h).choose_spec.1
theorem xiU_unitary (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (xiU h k)ᴴ * xiU h k = 1 := (uni h).choose_spec.2.1
theorem trace_xiU (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (g) : (xiU h g).trace = (ξ g).trace := (uni h).choose_spec.2.2 g
def generalLinearCoefficientSystem (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (complexGLSymmetricSpace n).CoefficientSystem (Fin d × Fin d) := cfU (isHW_xiU h) (xiU_unitary h)
theorem generalLinearCoefficientSystem_W (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (generalLinearCoefficientSystem h).W = TensorWithCartanTwist (xiU h) := rfl
theorem generalLinearCoefficientSystem_I (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (generalLinearCoefficientSystem h).I = Sw d := rfl
theorem generalLinearCoefficientSystem_dW (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (Z) : (generalLinearCoefficientSystem h).dW Z = dWm (hwA (isHW_xiU h)) Z.1 := rfl
theorem generalLinearCoefficientSystem_casimir (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (((generalLinearCoefficientSystem h).cas : ℝ) : ℂ) = casimirEigenvalue a := casimirEigenvalue_real a
theorem generalLinearCoefficientSystem_I_mul_I (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : (generalLinearCoefficientSystem h).I * (generalLinearCoefficientSystem h).I = 1 := Sw_mul_self
theorem generalLinearCoefficientSystem_tr (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (g) : ((generalLinearCoefficientSystem h).I * (generalLinearCoefficientSystem h).W g).trace = (ξ ((complexGLSymmetricSpace n).θ g * g)).trace := by
  rw [generalLinearCoefficientSystem_I, generalLinearCoefficientSystem_W, Wm_eq_kronecker, trace_Sw_mul_kronecker, ← trace_xiU h, trace_mul_comm, ← map_mul]
  rfl
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange.Sy
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin n → ℤ}
theorem ip_hermitian_skewHermitian {Y X : M n} (hY : Yᴴ = Y) (hX : Xᴴ = -X) : ip Y X = 0 := by
  rw [ip_eq_re_trace_of_hermitian hY]
  have c : star (Y * X).trace = -(Y * X).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hY, hX, neg_mul, trace_neg, trace_mul_comm]
  have := congrArg Complex.re c
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
theorem commutator_skewHermitian {X X' : M n} (h : Xᴴ = -X) (h' : X'ᴴ = -X') : (X * X' - X' * X)ᴴ = -(X * X' - X' * X) := by
  simp [conjTranspose_mul, h, h']
def generalLinearCartanBases (n : ℕ) : RealCartanDecompositionBases (Fin n) (ιP n) (ιK n) where
  X := SkewHermitianBasisMatrix
  Y := HermitianBasisMatrix₂
  c := cc
  c_anti := cc_anti
  brXY a j := by rw [commutator_Xv_Yv_eq_sum]; simp only [Complex.coe_smul]
  brYY i j := by rw [commutator_Yv_Yv_eq_sum]; simp only [Complex.coe_smul]
  yc i := (LinearMap.proj i).comp (hermitianCoordinates n)
  dec Z := by
    obtain ⟨y, x, e⟩ := span' Z
    have : ∀ i, ip (HermitianBasisMatrix₂ i) Z = y i := fun i => by
      have h1 : ip (HermitianBasisMatrix₂ i) (∑ j, y j • HermitianBasisMatrix₂ j) = y i := by
        simp only [realTraceInner_sum_right, realTraceInner_smul_right, ip_Yv_Yv_orthonormal, mul_ite, mul_one, mul_zero]
        simp
      have h2 : ip (HermitianBasisMatrix₂ i) (∑ b, x b • SkewHermitianBasisMatrix b) = 0 := by
        simp only [realTraceInner_sum_right, realTraceInner_smul_right, ip_hermitian_skewHermitian (hermitian_conjTranspose_Yv i) (conjTranspose_Xv_eq_neg _), mul_zero]
        simp
      rw [e, realTraceInner_add_right, h1, h2, add_zero]
    refine ⟨x, ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Complex.coe_smul]
    show Z = ∑ i, ip (HermitianBasisMatrix₂ i) Z • HermitianBasisMatrix₂ i + _
    simp only [this]
    exact e
  ycY i j := by
    show ip (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ j) = _
    rw [ip_Yv_Yv_orthonormal]
  ycX i b := ip_hermitian_skewHermitian (hermitian_conjTranspose_Yv i) (conjTranspose_Xv_eq_neg b)
  bracketXX i b c := ip_hermitian_skewHermitian (hermitian_conjTranspose_Yv i) (commutator_skewHermitian (conjTranspose_Xv_eq_neg b) (conjTranspose_Xv_eq_neg c))
end UnitaryBaseChange.Wt
end
end
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
def CsInf : Prop := ∀ (n : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (w : (complexGLSymmetricSpace n).CoefficientSystem δ) (π : LocalHarmonicAnalysis.UnitaryContinuousRep (GL (Fin n) ℂ))
  (dW : Sy.M n →ₗ[ℝ] Matrix δ δ ℂ), (∀ Z, w.dW Z = dW Z.1) → ∀ x : Finset (Sy.ιP n) × δ → SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace n) π,
  (∀ a, SmoothVectorEstimates.LeftKroneckerOperator δ _ (dLam ((Sy.cc a).map Complex.ofReal)) x + SmoothVectorEstimates.aa π w ((complexGLSymmetricSpace n).X a) x = 0) → x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange.Sy LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ} (Y : SymplecticTransfer.URep (GL (Fin n) ℂ))
def SmoothKFiniteVectors : Submodule ℂ (KFiniteVectorSpace Y) := (SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur Y)).comap (KFiniteVectorSpace Y).subtype
theorem DLs (u : KFiniteVectorSpace Y) (Z : (complexGLSymmetricSpace n).g) : (complexGLSymmetricSpace n).DL (LocalHarmonicAnalysis.ur Y) Z u.1 = (DL Y Z.1 u).1 := (hasDerivAt_lieAction Y Z.1 u).deriv
theorem DL_mem_Qs (X : M n) {u : KFiniteVectorSpace Y} (hu : u ∈ SmoothKFiniteVectors Y) : DL Y X u ∈ SmoothKFiniteVectors Y := by
  show (DL Y X u).1 ∈ SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur Y)
  rw [← DLs Y u ⟨X, Submodule.mem_top⟩]
  exact SmoothVectorEstimates.DL_mem_smooth hu _
def SmoothKFiniteLieAction := reR (fun X : M n => ((DL Y X).restrict (fun u hu => DL_mem_Qs Y X hu) : End ℂ (SmoothKFiniteVectors Y)))
  (fun X X' => LinearMap.ext fun v => Subtype.ext (by simp [map_add])) fun r X => LinearMap.ext fun v => Subtype.ext (by
    simp only [map_smul, LinearMap.coe_restrict_apply, LinearMap.smul_apply, Submodule.coe_smul]
    rfl)
theorem coe_DQ_eq_DL (X) (v : SmoothKFiniteVectors Y) : (SmoothKFiniteLieAction Y X v).1 = DL Y X v.1 := rfl
theorem lieR_DQ : IsRealLieHom (A := End ℂ (SmoothKFiniteVectors Y)) (SmoothKFiniteLieAction Y) := fun X X' => LinearMap.ext fun v => Subtype.ext (by
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Submodule.coe_sub, coe_DQ_eq_DL, lieAction_comm_bracket Y X' X v.1]
  abel)
def iS : SmoothKFiniteVectors Y →ₗ[ℂ] SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur Y) where
  toFun u := ⟨u.1.1, u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem iS_val (u) : (iS Y u).1 = u.1.1 := rfl
theorem iS_inj : Function.Injective (iS Y) := fun u v e => by
  have h := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext h)
theorem iS_D (Z : (complexGLSymmetricSpace n).g) (u) : iS Y (SmoothKFiniteLieAction Y Z.1 u) = SmoothVectorEstimates.D (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur Y) Z (iS Y u) := by
  apply Subtype.ext
  show (DL Y Z.1 u.1).1 = (complexGLSymmetricSpace n).DL (LocalHarmonicAnalysis.ur Y) Z u.1.1
  exact (DLs Y u.1 Z).symm
theorem X1 (a) : ((complexGLSymmetricSpace n).X a).1 = SkewHermitianBasisMatrix a := rfl
theorem Y1 (i) : ((complexGLSymmetricSpace n).Y i).1 = HermitianBasisMatrix₂ i := rfl
variable {J E E' : Type} [Fintype J] [DecidableEq J] [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
open UnitaryBaseChange.SmoothVectorEstimates (matrixTensorOperator_apply) in
theorem matrixTensorOperator_map (f : E →ₗ[ℂ] E') (B : Matrix J J ℂ) (T : End ℂ E) (T' : End ℂ E') (h : ∀ e, f (T e) = T' (f e)) (c : J → E) :
    (fun p => f (matrixTensorOperator B T c p)) = matrixTensorOperator B T' fun p => f (c p) := funext fun p => by
  simp [matrixTensorOperator_apply, h]
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : (complexGLSymmetricSpace n).CoefficientSystem δ) (dW : M n →ₗ[ℝ] Matrix δ δ ℂ)
  (hw : ∀ Z, w.dW Z = dW Z.1)
def Fc (c : Finset (ιP n) × δ → SmoothKFiniteVectors Y) : Finset (ιP n) × δ → SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur Y) := fun p => iS Y (c p)
theorem toSmoothCochain_injective : Function.Injective (Fc (δ := δ) Y) := fun c c' e => funext fun p => iS_inj Y (congrFun e p)
theorem Fc_zero_eq : Fc (δ := δ) Y 0 = 0 := funext fun p => map_zero _
open UnitaryBaseChange.SmoothVectorEstimates (matrixTensorOperator_apply) in
theorem matrixTensorOperator_add (A B : Matrix J J ℂ) (T : End ℂ E) (c : J → E) : matrixTensorOperator (A + B) T c = matrixTensorOperator A T c + matrixTensorOperator B T c := funext fun p => by
  simp [matrixTensorOperator_apply, add_smul, Finset.sum_add_distrib]
theorem gen_inv (f : E →ₗ[ℂ] E') (T : End ℂ E) (T' : End ℂ E') (h : ∀ e, f (T e) = T' (f e)) (N₁ N₂ : Matrix J J ℂ) (c : J → E) :
    (fun p => f ((matrixTensorOperator 1 T c + matrixTensorOperator (N₁ + N₂) 1 c) p)) =
      matrixTensorOperator N₂ 1 (fun p => f (c p)) + (matrixTensorOperator 1 T' (fun p => f (c p)) + matrixTensorOperator N₁ 1 (fun p => f (c p))) := by
  funext p
  have s1 : f (matrixTensorOperator 1 T c p) = _ := congrFun (matrixTensorOperator_map f 1 T T' h c) p
  have s2 : f (matrixTensorOperator N₁ 1 c p) = _ := congrFun (matrixTensorOperator_map f N₁ 1 1 (fun _ => rfl) c) p
  have s3 : f (matrixTensorOperator N₂ 1 c p) = _ := congrFun (matrixTensorOperator_map f N₂ 1 1 (fun _ => rfl) c) p
  simp only [matrixTensorOperator_add, Pi.add_apply, map_add, s1, s2, s3]
  abel
theorem gen_d {ι' : Type} [Fintype ι'] (f : E →ₗ[ℂ] E') (T : ι' → End ℂ E) (T' : ι' → End ℂ E') (h : ∀ i e, f (T i e) = T' i (f e))
    (A N : ι' → Matrix J J ℂ) (c : J → E) :
    (fun p => f ((∑ i, (matrixTensorOperator (A i) (T i) c + matrixTensorOperator (N i) 1 c)) p)) =
      ∑ i, (matrixTensorOperator (A i) (T' i) (fun p => f (c p)) + matrixTensorOperator (N i) 1 (fun p => f (c p))) := by
  funext p
  simp only [Finset.sum_apply, Pi.add_apply, map_sum, map_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← congrFun (matrixTensorOperator_map f (A i) (T i) (T' i) (h i) c) p, ← congrFun (matrixTensorOperator_map f (N i) 1 1 (fun _ => rfl) c) p]
theorem generalLinearCartanBases_X (a) : (generalLinearCartanBases n).X a = SkewHermitianBasisMatrix a := rfl
theorem generalLinearCartanBases_Y (a) : (generalLinearCartanBases n).Y a = HermitianBasisMatrix₂ a := rfl
theorem generalLinearCartanBases_c (a) : (generalLinearCartanBases n).c a = cc a := rfl
theorem Inv_def {ν κ V : Type} [Fintype ν] [LinearOrder ν] [Fintype κ] [AddCommGroup V] [Module ℂ V] (B : RealCartanDecompositionBases (Fin n) ν κ)
    (D : M n →ₗ[ℝ] Module.End ℂ V) (dW : M n →ₗ[ℝ] Matrix δ δ ℂ) (c : Finset ν × δ → V) : B.Inv D dW c ↔ ∀ a,
  matrixTensorOperator (1 : Matrix (Finset ν × δ) (Finset ν × δ) ℂ) (D (B.X a)) c +
    matrixTensorOperator ((1 : Matrix (Finset ν) (Finset ν) ℂ) ⊗ₖ dW (B.X a) + dLam ((B.c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) 1 c = 0 := Iff.rfl
section gen
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : LocalHarmonicAnalysis.UnitaryContinuousRep G} (w' : S.CoefficientSystem δ)
  {Q : Type} [AddCommGroup Q] [Module ℂ Q] (f : Q →ₗ[ℂ] SmoothVectorEstimates.SmoothVectors₄ S π) (hf : Function.Injective f)
include hf in
theorem inv_gen (T : End ℂ Q) (Z : S.g) (hT : ∀ u, f (T u) = SmoothVectorEstimates.D S π Z (f u)) (Mm : Matrix (Finset ι) (Finset ι) ℂ) (c : Finset ι × δ → Q) :
    matrixTensorOperator (1 : Matrix (Finset ι × δ) (Finset ι × δ) ℂ) T c + matrixTensorOperator ((1 : Matrix (Finset ι) (Finset ι) ℂ) ⊗ₖ w'.dW Z + Mm ⊗ₖ (1 : Matrix δ δ ℂ)) 1 c = 0 ↔
    SmoothVectorEstimates.LeftKroneckerOperator δ _ Mm (fun p => f (c p)) + SmoothVectorEstimates.aa π w' Z (fun p => f (c p)) = 0 := by
  have e := gen_inv f T (SmoothVectorEstimates.D S π Z) hT ((1 : Matrix (Finset ι) (Finset ι) ℂ) ⊗ₖ w'.dW Z) (Mm ⊗ₖ (1 : Matrix δ δ ℂ)) c
  have r : SmoothVectorEstimates.LeftKroneckerOperator δ _ Mm (fun p => f (c p)) + SmoothVectorEstimates.aa π w' Z (fun p => f (c p)) =
      matrixTensorOperator (Mm ⊗ₖ (1 : Matrix δ δ ℂ)) 1 (fun p => f (c p)) + (matrixTensorOperator 1 (SmoothVectorEstimates.D S π Z) (fun p => f (c p)) +
        matrixTensorOperator ((1 : Matrix (Finset ι) (Finset ι) ℂ) ⊗ₖ w'.dW Z) 1 (fun p => f (c p))) := rfl
  rw [r, ← e]
  constructor
  · intro h
    funext p
    rw [h]; simp
  · intro h
    funext p
    exact hf (by simpa using congrFun h p)
theorem d_gen (R : ι → End ℂ Q) (hR : ∀ i u, f (R i u) = SmoothVectorEstimates.D S π (S.Y i) (f u)) (c : Finset ι × δ → Q) :
    (fun p => f ((∑ i, (matrixTensorOperator (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (R i) c + matrixTensorOperator (eps ℂ i ⊗ₖ w'.dW (S.Y i)) 1 c)) p)) =
      SmoothVectorEstimates.dd π w' (fun p => f (c p)) := by
  have e := gen_d f R (fun i => SmoothVectorEstimates.D S π (S.Y i)) hR (fun i => eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (fun i => eps ℂ i ⊗ₖ w'.dW (S.Y i)) c
  rw [e]
  have r : ∀ i, (SmoothVectorEstimates.LeftKroneckerOperator δ (SmoothVectorEstimates.SmoothVectors₄ S π) (eps ℂ i) * SmoothVectorEstimates.aa π w' (S.Y i) : End ℂ _) (fun p => f (c p)) =
      matrixTensorOperator (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (SmoothVectorEstimates.D S π (S.Y i)) (fun p => f (c p)) +
        matrixTensorOperator (eps ℂ i ⊗ₖ w'.dW (S.Y i)) 1 (fun p => f (c p)) := fun i => by
    rw [SmoothVectorEstimates.aa, Module.End.mul_apply, LinearMap.add_apply, map_add, SmoothVectorEstimates.leftKroneckerOperator_eq, SmoothVectorEstimates.PP_eq_matrixTensorOperator, SmoothVectorEstimates.rightKroneckerOperator_eq, SmoothVectorEstimates.matrixTensorOperator_mul_apply, SmoothVectorEstimates.matrixTensorOperator_mul_apply,
      Matrix.mul_one, one_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, one_mul]
  exact ((LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => r i)).symm
end gen
include hw in
theorem inv_iff (c) : (generalLinearCartanBases n).Inv (SmoothKFiniteLieAction Y) dW c ↔
    ∀ a, SmoothVectorEstimates.LeftKroneckerOperator δ _ (dLam ((cc a).map Complex.ofReal)) (Fc Y c) + SmoothVectorEstimates.aa (LocalHarmonicAnalysis.ur Y) w ((complexGLSymmetricSpace n).X a) (Fc Y c) = 0 := by
  rw [Inv_def]
  simp only [generalLinearCartanBases_X, generalLinearCartanBases_c]
  refine forall_congr' fun a => ?_
  have := inv_gen w (iS Y) (iS_inj Y) (SmoothKFiniteLieAction Y (SkewHermitianBasisMatrix a)) ((complexGLSymmetricSpace n).X a) (fun u => by have := iS_D Y ((complexGLSymmetricSpace n).X a) u; rwa [X1] at this)
    (dLam ((cc a).map Complex.ofReal)) c
  rw [hw, X1] at this
  exact this
include hw in
theorem d_eq (c) : Fc Y ((generalLinearCartanBases n).d (SmoothKFiniteLieAction Y) dW c) = SmoothVectorEstimates.dd (LocalHarmonicAnalysis.ur Y) w (Fc Y c) := by
  have := d_gen w (iS Y) (fun i => SmoothKFiniteLieAction Y (HermitianBasisMatrix₂ i)) (fun i u => by have := iS_D Y ((complexGLSymmetricSpace n).Y i) u; rwa [Y1] at this) c
  simp only [hw, Y1] at this
  exact this
end UnitaryBaseChange.Wt
end
end
