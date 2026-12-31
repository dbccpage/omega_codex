import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Form
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.C
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem permMatrix_conjTranspose_mul_self (σ : Equiv.Perm (Fin n)) : (σ.permMatrix 𝕜)ᴴ * σ.permMatrix 𝕜 = 1 := by
  rw [conjTranspose_permMatrix, ← permMatrix_mul]; simp
def pmG (𝕜 : Type) [RCLike 𝕜] (σ : Equiv.Perm (Fin n)) : G 𝕜 n :=
  ⟨σ.permMatrix 𝕜, (σ.permMatrix 𝕜)ᴴ, mul_eq_one_comm.1 (permMatrix_conjTranspose_mul_self σ), permMatrix_conjTranspose_mul_self σ⟩
theorem permElement_mem_compact (σ : Equiv.Perm (Fin n)) : pmG 𝕜 σ ∈ MaximalCompactGL 𝕜 n := mem_unitaryMaximalCompact.2 (permMatrix_conjTranspose_mul_self σ)
theorem permElement_val_apply (σ : Equiv.Perm (Fin n)) (a b) : (pmG 𝕜 σ).val a b = if b = σ a then 1 else 0 := by
  simp [pmG, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
theorem adjoint_permElement_diag (σ : Equiv.Perm (Fin n)) (Z : Mx 𝕜 n) (a) : Ad (pmG 𝕜 σ) Z a a = Z (σ a) (σ a) := by
  show ((pmG 𝕜 σ).val * Z * ((pmG 𝕜 σ).val)ᴴ) a a = _
  simp [mul_apply, conjTranspose_apply, permElement_val_apply, apply_ite]
theorem Ad_ap (g : G 𝕜 n) (Z : Mx 𝕜 n) : Ad g Z = g.val * Z * (g⁻¹).val := rfl
theorem Ad_mul (g h : G 𝕜 n) (Z : Mx 𝕜 n) : Ad (g * h) Z = Ad g (Ad h Z) := by
  simp only [Ad_ap, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
theorem Ad_one (Z : Mx 𝕜 n) : Ad 1 Z = Z := by simp [Ad_ap]
theorem Ad_tr (g : G 𝕜 n) (Z : Mx 𝕜 n) : (Ad g Z).trace = Z.trace := by
  rw [Ad_ap, trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
theorem qc1 : IsQuasiCharacter₂ (fun _ : 𝕜 => (1 : ℂ)) := ⟨rfl, by simp, contDiffOn_const, by simp⟩
abbrev c1 (b : G 𝕜 n) : ℂ := cB (fun _ _ => 1) b
theorem key1 {F : G 𝕜 n → ℂ} (hF : ∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n, F (t * k) = F k)
    (b k : G 𝕜 n) (hb : b.val.BlockTriangular id) (hk : k ∈ MaximalCompactGL 𝕜 n) :
    c1 (bP (b * k)) * F (iwasawaCompactPart (b * k)) = c1 b * F k := by
  obtain ⟨t, h1, h2, h3, h4⟩ := LocalHarmonicAnalysis.Lr.B.cmp hb hk (bP_blockTriangular _) (kP_mem_KK _) (eq_bP_mul_kP (b * k))
  rw [h4, hF t h1 h2 k hk]
  conv_rhs => rw [h3, c1, borelCharacter_mul (fun _ => qc1) (bP_blockTriangular _) h2, borelCharacter_of_mem_maximalCompact h2 h1]
  simp
def exD (F : G 𝕜 n → ℂ) (g : G 𝕜 n) : ℂ := c1 (bP g) * (c1 (bP g) * F (iwasawaCompactPart g))
theorem densityExtension_borel_mul_compact {F : G 𝕜 n → ℂ} (hF : ∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n, F (t * k) = F k)
    (b k : G 𝕜 n) (hb : b.val.BlockTriangular id) (hk : k ∈ MaximalCompactGL 𝕜 n) :
    exD F (b * k) = (∏ a, (‖b.val a a‖ : ℂ) ^ (2 * (dk 𝕜 : ℂ) * rhoB n a)) * F k := by
  have := key1 (F := fun _ => 1) (fun _ _ _ _ _ => rfl) b k hb hk
  simp only [mul_one] at this
  rw [exD, key1 hF b k hb hk, this, ← mul_assoc]
  congr 1
  simp only [c1, cB, one_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Complex.cpow_add _ _ (by simpa using tri_ne hb a)]
  congr 1; ring
theorem densityExtension_equivariant {F : G 𝕜 n → ℂ} (hF : ∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n, F (t * k) = F k) :
    EqD (exD F) := fun b g hb => by
  obtain ⟨b', k, h1, h2, rfl⟩ := iwasawa_decomposition₂ g
  rw [← mul_assoc, densityExtension_borel_mul_compact hF (b * b') k (hb.mul h2) h1, densityExtension_borel_mul_compact hF b' k h2 h1, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Units.val_mul, tri_diag hb h2, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
theorem smooth_densityExtension {F : G 𝕜 n → ℂ} (s : SmoothG F) : SmoothG (exD F) :=
  (sm_cB_bP fun _ => qc1).mul ((sm_cB_bP fun _ => qc1).mul (Loc.smoothG_comp s (θ := iwasawaCompactPart) sm_kP_entry))
def dgF (κ : Fin n → ℂ) : Mx 𝕜 n →ₗ[ℝ] ℂ where
  toFun Z := ∑ a, (RCLike.re (Z a a) : ℝ) * κ a
  map_add' Z Y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c Z := by simp [Finset.mul_sum, mul_assoc, RCLike.smul_re]
theorem diagonalFunctional_apply (κ : Fin n → ℂ) (Z : Mx 𝕜 n) : dgF κ Z = ∑ a, (RCLike.re (Z a a) : ℝ) * κ a := rfl
theorem left_lie {F : G 𝕜 n → ℂ} (s : SmoothG F)
    (hF : ∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n, F (t * k) = F k)
    {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (l : Mx 𝕜 n →ₗ[ℝ] ℂ) (ν : Fin n → ℂ)
    (h1 : ∀ Y, Yᴴ = -Y → HasDerivAt (fun t => F (matrixExpGL Y t * k)) (l Y) 0)
    (h2 : ∀ i j z, i < j → l (single i j z) = 0) (h3 : ∀ a, l (DiagonalMatrixUnit 𝕜 a) = ν a * F k) (Z) :
    lD (Ad k⁻¹ Z) (exD F) k = l Z + dgF (fun a => 2 * (dk 𝕜 : ℂ) * rhoB n a - ν a) Z * F k := by
  have key : ∀ Z z, HasDerivAt (fun t => exD F (matrixExpGL Z t * k)) z 0 → lD (Ad k⁻¹ Z) (exD F) k = z := fun Z z d => lD_eq_of_hasDerivAt (by
    convert d using 3 with t
    show k * matrixExpGL ((k⁻¹).val * Z * (k⁻¹⁻¹).val) t = _
    rw [expG_conj]; group)
  let P : Submodule ℝ (Mx 𝕜 n) := LinearMap.eqLocus (LinearMap.proj k ∘ₗ lX (smooth_densityExtension s) ∘ₗ Ad k⁻¹)
    (l + (LinearMap.mulRight ℝ (F k)) ∘ₗ dgF (fun a => 2 * (dk 𝕜 : ℂ) * rhoB n a - ν a))
  have mP : ∀ Z, Z ∈ P ↔ lD (Ad k⁻¹ Z) (exD F) k = l Z + dgF (fun a => 2 * (dk 𝕜 : ℂ) * rhoB n a - ν a) Z * F k :=
    fun Z => Iff.rfl
  have e1 : ∀ c ∈ MaximalCompactGL 𝕜 n, exD F c = F c := fun c hc => by
    simpa using densityExtension_borel_mul_compact hF 1 c blockTriangular_one hc
  rw [← mP, ← sub_add_cancel Z (prA Z)]
  refine add_mem (sub_prA_mem_of_skew_of_single P (fun Y hY => (mP _).2 (key _ _ ?_)) (fun i j c ij => (mP _).2 (key _ _ ?_)) Z)
    (P.sum_mem fun a _ => P.smul_mem _ ((mP _).2 (key _ _ ?_)))
  · have z (a) : RCLike.re (Y a a) = 0 := by
      have := congrArg RCLike.re (congrFun (congrFun hY a) a)
      simp at this; linarith
    simp only [diagonalFunctional_apply, z, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine (h1 Y hY).congr_of_eventuallyEq (.of_forall fun t => e1 _ (mul_mem (LocalHarmonicAnalysis.Lr.P.sk_K hY t) hk))
  · have z (a) (c : 𝕜) : single i j c a a = 0 := by rw [single_apply, if_neg (by omega)]
    simp only [h2 i j c ij, diagonalFunctional_apply, z, map_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine (hasDerivAt_const (0 : ℝ) (F k)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    beta_reduce
    rw [densityExtension_borel_mul_compact hF _ _ (by
      rw [exp_n ij.ne]; exact blockTriangular_one.add (blockTriangular_single (b := id) ij.le _)) hk, exp_n ij.ne]
    simp [z]
  · have e : l (DiagonalMatrixUnit 𝕜 a) + dgF (fun a => 2 * (dk 𝕜 : ℂ) * rhoB n a - ν a) (DiagonalMatrixUnit 𝕜 a) * F k =
        2 * (dk 𝕜 : ℂ) * rhoB n a * F k := by
      rw [h3, diagonalFunctional_apply, Finset.sum_eq_single a (fun b _ x => by simp [DiagonalMatrixUnit, x.symm]) (by simp)]
      simp [DiagonalMatrixUnit]; ring
    rw [e]
    have d (μ : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t * μ) * F k) (μ * F k) 0 := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const μ).cexp).mul_const (F k)
    refine (d _).congr_of_eventuallyEq (.of_forall fun t => ?_)
    beta_reduce
    rw [densityExtension_borel_mul_compact hF _ _ (by rw [HH_eq_hD_single, expG_hD_val]; exact blockTriangular_diagonal _) hk, HH_eq_hD_single, expG_hD_val]
    congr 1
    rw [Finset.prod_eq_single a (fun b _ x => by simp [hD, x]) (by simp)]
    simp only [hD, diagonal_apply_eq, Pi.single_eq_same, mul_one, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _),
      ofReal_cpow_eq_exp_log (Real.exp_pos _), Real.log_exp]
theorem continuous_diagonalFunctional_adjoint (κ : Fin n → ℂ) (X : Mx 𝕜 n) : Continuous fun c : MaximalCompactGL 𝕜 n => dgF κ (Ad c.1 X) := by
  simp only [diagonalFunctional_apply, Ad_ap]
  refine continuous_finsetSum _ fun a _ => Continuous.mul (Complex.continuous_ofReal.comp (RCLike.continuous_re.comp
    (Continuous.matrix_elem ?_ a a))) continuous_const
  exact ((Units.continuous_val.comp continuous_subtype_val).matrix_mul continuous_const).matrix_mul
    (Units.continuous_coe_inv.comp continuous_subtype_val)
theorem integral_adjoint_sub_trace_eq_zero {F : G 𝕜 n → ℂ} (s : SmoothG F)
    (hF : ∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n, F (t * k) = F k)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ k ∈ MaximalCompactGL 𝕜 n, F (pmG 𝕜 σ * k) = F k)
    (l : MaximalCompactGL 𝕜 n → Mx 𝕜 n →ₗ[ℝ] ℂ) (e : ℂ) (ν : Fin n → ℂ)
    (hν : ∀ a, ν a + ν (σ a) = 2 * (dk 𝕜 : ℂ) * (rhoB n a + rhoB n (σ a)))
    (h1 : ∀ k Y, Yᴴ = -Y → HasDerivAt (fun t => F (matrixExpGL Y t * k.1)) (l k Y) 0)
    (h2 : ∀ k i j z, i < j → l k (single i j z) = 0) (h3 : ∀ k a, l k (DiagonalMatrixUnit 𝕜 a) = (e + ν a) * F k) (X) :
    ∫ k : MaximalCompactGL 𝕜 n, (l k (Ad k.1 X) - e * (RCLike.re X.trace : ℝ) * F k) ∂hm _ = 0 := by
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  set κ : Fin n → ℂ := fun a => 2 * (dk 𝕜 : ℂ) * rhoB n a - ν a
  have p (k : MaximalCompactGL 𝕜 n) : l k (Ad k.1 X) - e * (RCLike.re X.trace : ℝ) * F k =
      lD X (exD F) k - dgF κ (Ad k.1 X) * F k := by
    have := left_lie s hF k.2 (l k) _ (h1 k) (h2 k) (h3 k) (Ad k.1 X)
    rw [← Ad_mul, inv_mul_cancel, Ad_one] at this
    rw [this, ← Ad_tr k.1 X]
    simp only [diagonalFunctional_apply, κ, trace, diag, map_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have c : Continuous fun k : MaximalCompactGL 𝕜 n => dgF κ (Ad k.1 X) * F k :=
    (continuous_diagonalFunctional_adjoint κ X).mul ((continuous_of_smoothG₂ s).comp continuous_subtype_val)
  have z : ∫ k : MaximalCompactGL 𝕜 n, dgF κ (Ad k.1 X) * F k ∂hm _ = 0 := by
    have a := integral_mul_left_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k : MaximalCompactGL 𝕜 n => dgF κ (Ad k.1 X) * F k) ⟨_, permElement_mem_compact σ⟩
    have b (k : MaximalCompactGL 𝕜 n) : dgF κ (Ad (pmG 𝕜 σ * k.1) X) * F (pmG 𝕜 σ * k.1) = -(dgF κ (Ad k.1 X) * F k) := by
      rw [hσ _ k.2, Ad_mul, diagonalFunctional_apply, diagonalFunctional_apply, ← neg_mul, ← Finset.sum_neg_distrib, ← Equiv.sum_comp σ
        fun a => -(((RCLike.re (Ad k.1 X a a) : ℝ) : ℂ) * κ a)]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [adjoint_permElement_diag, show κ a = -κ (σ a) by simp only [κ]; linear_combination -hν a]; ring
    simp only [Subgroup.coe_mul, b, integral_neg] at a
    linear_combination (-1 / 2 : ℂ) * a
  simp only [p]
  rw [integral_sub (integrable_maximalCompact_of_continuous (F := fun k : MaximalCompactGL 𝕜 n => lD X (exD F) k) ((continuous_of_smoothG₂ (smoothG_lieDerivative (smooth_densityExtension s) X)).comp continuous_subtype_val)) (integrable_maximalCompact_of_continuous c), z,
    inv_lie LocalHarmonicAnalysis.Lr.inv (smooth_densityExtension s) (densityExtension_equivariant hF), sub_zero]
end InducedModule.Form
end
