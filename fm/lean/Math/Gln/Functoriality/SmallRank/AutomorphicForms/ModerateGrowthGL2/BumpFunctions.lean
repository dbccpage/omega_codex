import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.IntegrationByParts
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.ConjugationInvariantBump₂
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
def nq {𝕜 : Type} [RCLike 𝕜] (B : M2 𝕜) : ℝ := ∑ a, ∑ b, ‖B a b‖ ^ 2
theorem nq_eq_trace_conjTranspose_mul {𝕜 : Type} [RCLike 𝕜] (B : M2 𝕜) : ((nq B : ℝ) : 𝕜) = trace (Bᴴ * B) := by
  simp only [nq, trace, diag_apply, mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  rw [Finset.sum_comm]
  push_cast
  rfl
theorem nq_conj_unitary {𝕜 : Type} [RCLike 𝕜] (k : G2 𝕜) (hk : k.valᴴ * k.val = 1) (B : M2 𝕜) :
    nq (k.val * B * k⁻¹.val) = nq B := by
  have e : k⁻¹.val = k.valᴴ := by
    have : k.valᴴ * k.val * k⁻¹.val = k⁻¹.val := by rw [hk, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  have m : (k.val * B * k.valᴴ)ᴴ * (k.val * B * k.valᴴ) = k.val * (Bᴴ * B * k.valᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc k.valᴴ k.val, hk, Matrix.one_mul]
  rw [nq_eq_trace_conjTranspose_mul, nq_eq_trace_conjTranspose_mul, e, m, trace_mul_comm, Matrix.mul_assoc, hk, Matrix.mul_one]
theorem zero_le_nq {𝕜 : Type} [RCLike 𝕜] (B : M2 𝕜) : 0 ≤ nq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
theorem norm_entry_sq_le {𝕜 : Type} [RCLike 𝕜] (B : M2 𝕜) (a b) : ‖B a b‖ ^ 2 ≤ nq B :=
  (Finset.single_le_sum (f := fun b => ‖B a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖B a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
theorem mat_le {𝕜 : Type} [RCLike 𝕜] (B : M2 𝕜) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ a b, ‖B a b‖ ≤ s) : ‖B‖ ≤ 2 * s := by
  rw [Matrix.linfty_opNorm_def]
  lift s to ℝ≥0 using s0
  have : (Finset.univ.sup fun i => ∑ j, ‖B i j‖₊) ≤ 2 * s := Finset.sup_le fun i _ => by
    have t : ∀ b, ‖B i b‖₊ ≤ s := fun b => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact h i b
    simp only [Fin.sum_univ_two, two_mul]
    exact add_le_add (t 0) (t 1)
  exact_mod_cast this
variable {K : Type} [Field K] [NumberField K]
def q (A : ArchimedeanMatrixAlgebra₂ K 2) : ℝ := ∑ w, nq (A.1 w) + ∑ w, nq (A.2 w)
theorem q_nonneg (A : ArchimedeanMatrixAlgebra₂ K 2) : 0 ≤ q A :=
  add_nonneg (Finset.sum_nonneg fun _ _ => zero_le_nq _) (Finset.sum_nonneg fun _ _ => zero_le_nq _)
theorem le_q1 (A : ArchimedeanMatrixAlgebra₂ K 2) (w) : nq (A.1 w) ≤ q A :=
  (Finset.single_le_sum (f := fun w => nq (A.1 w)) (fun _ _ => zero_le_nq _) (Finset.mem_univ w)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => zero_le_nq _))
theorem le_q2 (A : ArchimedeanMatrixAlgebra₂ K 2) (w) : nq (A.2 w) ≤ q A :=
  (Finset.single_le_sum (f := fun w => nq (A.2 w)) (fun _ _ => zero_le_nq _) (Finset.mem_univ w)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => zero_le_nq _))
theorem norm_le_q (A : ArchimedeanMatrixAlgebra₂ K 2) : ‖A‖ ≤ 2 * √(q A) := by
  have s0 := Real.sqrt_nonneg (q A)
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => mat_le _ s0 fun a b => ?_)
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => mat_le _ s0 fun a b => ?_)
  · exact (le_abs_self _).trans (Real.abs_le_sqrt ((norm_entry_sq_le _ a b).trans (le_q1 A w)))
  · exact (le_abs_self _).trans (Real.abs_le_sqrt ((norm_entry_sq_le _ a b).trans (le_q2 A w)))
theorem contDiff_normSqFunction : ContDiff ℝ ∞ (q : ArchimedeanMatrixAlgebra₂ K 2 → ℝ) := by
  have c1 (w a b) : ContDiff ℝ ∞ fun A : ArchimedeanMatrixAlgebra₂ K 2 => A.1 w a b :=
    (LinearMap.toContinuousLinearMap ({ toFun := fun A : ArchimedeanMatrixAlgebra₂ K 2 => A.1 w a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : ArchimedeanMatrixAlgebra₂ K 2 →ₗ[ℝ] ℝ)).contDiff
  have c2 (w a b) : ContDiff ℝ ∞ fun A : ArchimedeanMatrixAlgebra₂ K 2 => A.2 w a b :=
    (LinearMap.toContinuousLinearMap ({ toFun := fun A : ArchimedeanMatrixAlgebra₂ K 2 => A.2 w a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : ArchimedeanMatrixAlgebra₂ K 2 →ₗ[ℝ] ℂ)).contDiff
  exact (ContDiff.sum fun w _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ => (c1 w a b).norm_sq ℝ).add
    (ContDiff.sum fun w _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ => (c2 w a b).norm_sq ℝ)
def iK (κ : ArchimedeanGL₃ K 2) : Prop := (∀ w, (κ.1 w).valᴴ * (κ.1 w).val = 1) ∧ ∀ w, (κ.2 w).valᴴ * (κ.2 w).val = 1
theorem q_conj {κ : ArchimedeanGL₃ K 2} (h : iK κ) (x : ArchimedeanGL₃ K 2) : q (rI (κ * x * κ⁻¹) - 1) = q (rI x - 1) := by
  have e : rI (κ * x * κ⁻¹) - 1 = rI κ * (rI x - 1) * rI κ⁻¹ := by
    have t : rI κ * rI κ⁻¹ = (1 : ArchimedeanMatrixAlgebra₂ K 2) := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, t]
  rw [e]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => nq_conj_unitary _ (h.1 w) _)
    (Finset.sum_congr rfl fun w _ => nq_conj_unitary _ (h.2 w) _)
def bf (ε : ℝ) (M : ArchimedeanMatrixAlgebra₂ K 2) : ℂ := ((Real.smoothTransition (1 - q (M - 1) / ε) : ℝ) : ℂ)
theorem contDiff_bump {ε : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (bf (K := K) ε) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_normSqFunction.comp (contDiff_id.sub contDiff_const)).div_const ε))))
theorem lt_of_bump_ne_zero {ε : ℝ} (ε0 : 0 < ε) {M : ArchimedeanMatrixAlgebra₂ K 2} (h : bf ε M ≠ 0) : q (M - 1) < ε := by
  by_contra c
  refine h ?_
  have : 1 - q (M - 1) / ε ≤ 0 := by
    rw [sub_nonpos, one_le_div ε0]; exact not_lt.1 c
  simp [bf, Real.smoothTransition.zero_of_nonpos this]
theorem bump_apply_one {ε : ℝ} : bf ε (1 : ArchimedeanMatrixAlgebra₂ K 2) = 1 := by
  have : q (0 : ArchimedeanMatrixAlgebra₂ K 2) = 0 := by simp [q, nq]
  simp [bf, this]
theorem bump_conj {κ : ArchimedeanGL₃ K 2} (h : iK κ) (ε) (x : ArchimedeanGL₃ K 2) : bf ε (rI (κ * x * κ⁻¹)) = bf ε (rI x) := by
  simp only [bf, q_conj h]
theorem ex_bump {U : Set (ArchimedeanGL₃ K 2)} (hU : U ∈ 𝓝 1) : ∃ ε > 0, (glL (RP K) (CP K) 2).Test (bf ε) ∧
    (∀ x, q (rI x - 1) < ε → x ∈ U) ∧ ∃ C : Set (ArchimedeanGL₃ K 2), IsCompact C ∧ ∀ x, q (rI x - 1) < ε → x ∈ C := by
  have : ProperSpace (ArchimedeanMatrixAlgebra₂ K 2) := FiniteDimensional.proper ℝ _
  have emb : IsOpenEmbedding (rI : ArchimedeanGL₃ K 2 → ArchimedeanMatrixAlgebra₂ K 2) := ⟨(glL (RP K) (CP K) 2).emb, L2.isOpen_range_archimedeanMatrix⟩
  have h1 : (rI : ArchimedeanGL₃ K 2 → ArchimedeanMatrixAlgebra₂ K 2) '' U ∈ 𝓝 (1 : ArchimedeanMatrixAlgebra₂ K 2) := by
    simpa using emb.isOpenMap.image_mem_nhds hU
  obtain ⟨δ, δ0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have cK : IsCompact ((rI : ArchimedeanGL₃ K 2 → ArchimedeanMatrixAlgebra₂ K 2) ⁻¹' Metric.closedBall 1 δ) :=
    (emb.isInducing.isCompact_preimage_iff (hδ.trans (image_subset_range _ _))).2 (isCompact_closedBall _ _)
  have ball : ∀ x : ArchimedeanGL₃ K 2, q (rI x - 1) < (δ / 2) ^ 2 → rI x ∈ Metric.closedBall (1 : ArchimedeanMatrixAlgebra₂ K 2) δ := fun x hx => by
    have := (Real.sqrt_lt' (by positivity)).2 hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_le_q (rI x - 1)]
  refine ⟨(δ / 2) ^ 2, by positivity, ⟨contDiff_bump, HasCompactSupport.of_support_subset_isCompact cK fun g hg =>
    ball g (lt_of_bump_ne_zero (by positivity) hg)⟩, fun x hx => ?_, _, cK, ball⟩
  obtain ⟨y, hy, e⟩ := hδ (ball x hx)
  exact emb.injective e ▸ hy
theorem conj_pres (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {κ : ArchimedeanGL₃ K 2} (h : iK κ) :
    ν.map (fun x => κ * x * κ⁻¹) = ν := by
  obtain ⟨ε, ε0, -, -, C, Cc, hC⟩ := ex_bump (K := K) Filter.univ_mem
  have ce : Continuous fun x : ArchimedeanGL₃ K 2 => κ * x * κ⁻¹ := by fun_prop
  have ce' : Continuous fun x : ArchimedeanGL₃ K 2 => κ⁻¹ * x * κ⁻¹⁻¹ := by fun_prop
  have hm : (ν.map fun x => κ * x * κ⁻¹).IsHaarMeasure := (MulAut.conj κ).isHaarMeasure_map ν ce ce'
  have cr : Continuous (rI : ArchimedeanGL₃ K 2 → ArchimedeanMatrixAlgebra₂ K 2) := (glL (RP K) (CP K) 2).emb.continuous
  have Eo : IsOpen {x : ArchimedeanGL₃ K 2 | q (rI x - 1) < ε} :=
    isOpen_lt (contDiff_normSqFunction.continuous.comp (cr.sub continuous_const)) continuous_const
  have o1 : (1 : ArchimedeanGL₃ K 2) ∈ {x : ArchimedeanGL₃ K 2 | q (rI x - 1) < ε} := by
    have : q (0 : ArchimedeanMatrixAlgebra₂ K 2) = 0 := by simp [q, nq]
    simpa [this] using ε0
  refine SymplecticTransfer.haar_unique (B := {x : ArchimedeanGL₃ K 2 | q (rI x - 1) < ε}) _ ν ?_ (Eo.measure_pos ν ⟨1, o1⟩).ne'
    ((measure_mono hC).trans_lt Cc.measure_lt_top).ne
  rw [Measure.map_apply ce.measurable Eo.measurableSet]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, q_conj h]
end GT.ConjugationInvariantBump₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.ConjugationInvariantBump₂
open AutomorphicRepresentationsGL RankinSelbergTheory SymplecticTransfer
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
variable {K : Type} [Field K] [NumberField K]
theorem c_pt {φ : AdelicGLTwo₄ K → ℂ} (hφ : Continuous φ) (g : AdelicGLTwo₄ K) : Continuous fun x : ArchimedeanGL₃ K 2 => φ (g * (x, 1)) :=
  hφ.comp (continuous_const.mul (continuous_id.prodMk continuous_const))
theorem integrable_convolution_integrand₆ (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} (t : (glL (RP K) (CP K) 2).Test a)
    {φ : AdelicGLTwo₄ K → ℂ} (hφ : Continuous φ) (g : AdelicGLTwo₄ K) : Integrable (fun x => a (rI x) * φ (g * (x, 1))) ν :=
  (Continuous.mul t.cont (c_pt hφ g)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right t.2)
theorem cv_mul_eq_of_eigenfunction (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {κ : ArchimedeanGL₃ K 2} (hκ : iK κ) {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ}
    (t : (glL (RP K) (CP K) 2).Test a) (ha : ∀ x, a (rI (κ * x * κ⁻¹)) = a (rI x)) {φ : AdelicGLTwo₄ K → ℂ} (hφ : Continuous φ)
    {c : ℂ} (h : ∀ g, φ (g * (κ, 1)) = c * φ g) (g : AdelicGLTwo₄ K) : GT.cv ν a φ (g * (κ, 1)) = c * GT.cv ν a φ g := by
  have ce : Continuous fun x : ArchimedeanGL₃ K 2 => κ * x * κ⁻¹ := by fun_prop
  have cF : Continuous fun x : ArchimedeanGL₃ K 2 => a (rI x) * φ (g * (x, 1)) := Continuous.mul t.cont (c_pt hφ g)
  have e := integral_map (μ := ν) ce.aemeasurable (f := fun x => a (rI x) * φ (g * (x, 1))) cF.aestronglyMeasurable
  rw [conj_pres ν hκ] at e
  simp only [GT.cv]
  rw [e, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have m : g * (κ, 1) * (x, 1) = g * (κ * x * κ⁻¹, 1) * (κ, 1) := by
    simp only [mul_assoc, Prod.mk_mul_mk, mul_one, inv_mul_cancel]
  show a (rI x) * φ (g * (κ, 1) * (x, 1)) = c * (a (rI (κ * x * κ⁻¹)) * φ (g * (κ * x * κ⁻¹, 1)))
  rw [m, h, ha, mul_left_comm]
theorem iK_jR_of_mem_KU (w : RP K) {k : G2 ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin 2)) : iK (jR (ι := Fin 2) w k).1 := by
  refine ⟨fun w' => ?_, fun w' => ?_⟩
  · by_cases e : w' = w
    · subst e; simpa [jR] using Loc.mem_unitaryMaximalCompact.1 hk
    · simp [jR, Pi.mulSingle_eq_of_ne e]
  · simp [jR]
theorem iK_jC_of_mem_KU (w : CP K) {k : G2 ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin 2)) : iK (jC (ι := Fin 2) w k).1 := by
  refine ⟨fun w' => ?_, fun w' => ?_⟩
  · simp [jC]
  · by_cases e : w' = w
    · subst e; simpa [jC] using Loc.mem_unitaryMaximalCompact.1 hk
    · simp [jC, Pi.mulSingle_eq_of_ne e]
theorem sum_translate_convolution_eq_zero (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} (t : (glL (RP K) (CP K) 2).Test a)
    {φ : AdelicGLTwo₄ K → ℂ} (hφ : Continuous φ) (v : AdelicSymplecticBasics.Pl K) (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → AutomorphicComparison.GLv (Fin 2) v)
    (h : ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ = 0) : ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) (GT.cv ν a φ) = 0 := by
  funext y
  have comm : ∀ (k : AutomorphicComparison.GLv (Fin 2) v) (x : ArchimedeanGL₃ K 2), finitePlaceEmbeddingGL v k * (x, 1) = ((x, 1) : AdelicGLTwo₄ K) * finitePlaceEmbeddingGL v k := fun k x =>
    Prod.ext (by simp [finitePlaceEmbeddingGL]) (by simp [finitePlaceEmbeddingGL])
  have e : ∀ i, rt (finitePlaceEmbeddingGL v (g i)) (GT.cv ν a φ) y = ∫ x, a (rI x) * φ (y * (x, 1) * finitePlaceEmbeddingGL v (g i)) ∂ν := fun i => by
    simp only [rt, GT.cv, mul_assoc, comm]
  have hi : ∀ i, Integrable (fun x => a (rI x) * φ (y * (x, 1) * finitePlaceEmbeddingGL v (g i))) ν := fun i => by
    simpa only [mul_assoc, comm] using integrable_convolution_integrand₆ ν t hφ (y * finitePlaceEmbeddingGL v (g i))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.zero_apply]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (hi i).const_mul _]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
  have := congrFun h (y * (x, 1))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, Pi.zero_apply] at this
  show ∑ i, c i * (a (rI x) * φ (y * (x, 1) * finitePlaceEmbeddingGL v (g i))) = 0
  simp only [mul_left_comm (c _), ← Finset.mul_sum, this, mul_zero]
theorem exists_nonneg_real_eq_bump (ε : ℝ) (M : ArchimedeanMatrixAlgebra₂ K 2) : ∃ s : ℝ, 0 ≤ s ∧ bf ε M = s :=
  ⟨_, Real.smoothTransition.nonneg _, rfl⟩
end GT.ConjugationInvariantBump₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.ConjugationInvariantBump₂
open AutomorphicRepresentationsGL RankinSelbergTheory SymplecticTransfer
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
section orth
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (c : ι → ℂ) (X Y : ι → M2 𝕜) (lam : ℂ)
def ds (α : G2 𝕜 → ℂ) (h : G2 𝕜) : ℂ := ∑ i, c i * LR (Y i) (LR (X i) α) h - lam * α h
variable {c X Y lam} {α : G2 𝕜 → ℂ}
theorem cLR (hα : SmoothG α) (A B : M2 𝕜) : Continuous (LR B (LR A α)) :=
  ((GT.calc 𝕜).1 _ 0 ((GT.calc 𝕜).1 _ B ((GT.calc 𝕜).1 _ A hα).1).1).2.2.1
theorem continuous_casimirSubEigenvalue (hα : SmoothG α) : Continuous (ds c X Y lam α) := by
  show Continuous fun h => ∑ i, c i * LR (Y i) (LR (X i) α) h - lam * α h
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul (cLR hα _ _)).sub
    (continuous_const.mul ((GT.calc 𝕜).1 _ 0 hα).2.2.1)
theorem hasCompactSupport_ds (ca : HasCompactSupport α) : HasCompactSupport (ds c X Y lam α) :=
  (FlowIntegrationByParts.cs_sum fun i => (FlowIntegrationByParts.cs_LR (FlowIntegrationByParts.cs_LR ca _) _).mul_left).sub ca.mul_left
theorem smooth_mul_right (hα : SmoothG α) (y : G2 𝕜) : SmoothG fun h => α (h * y) := Loc.smoothG_rightTranslate hα y
theorem leftLieDeriv_rightTranslate (Z : M2 𝕜) (f : G2 𝕜 → ℂ) (y h : G2 𝕜) : LL Z (fun h => f (h * y)) h = LL Z f (h * y) := by
  simp only [LL, mul_assoc]
theorem ds_comp_mul_right (hA : AdInv c X Y) (hα : SmoothG α) (y h : G2 𝕜) :
    ds c X Y lam (fun h => α (h * y)) h = ds c X Y lam α (h * y) := by
  have H := (GT.calc 𝕜).2.2 ι c X Y
  simp only [ds, H _ hA hα, H _ hA (smooth_mul_right hα y)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : LL (Y i) (fun h => α (h * y)) = fun h => LL (Y i) α (h * y) := funext (leftLieDeriv_rightTranslate _ α y)
  rw [this, leftLieDeriv_rightTranslate]
variable [MeasurableSpace (G2 𝕜)] [BorelSpace (G2 𝕜)] {μ : Measure (G2 𝕜)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem integral_second_order_operator_by_parts (hα : SmoothG α) (ca : HasCompactSupport α) {u : G2 𝕜 → ℂ} (su : Sm2 u) :
    ∫ h, ds c X Y lam α h * u h ∂μ = ∫ h, α h * (∑ i, c i * LR (X i) (LR (Y i) u) h - lam * u h) ∂μ := by
  have H := GT.calc 𝕜
  have cα : Continuous α := (H.1 _ 0 hα).2.2.1
  have cu : Continuous u := (H.2.1 u 0 0 su).1
  have cW : ∀ i, Continuous (LR (X i) (LR (Y i) u)) := fun i => (H.2.1 u (X i) (Y i) su).2.2.1
  have sB : ∀ i, Continuous (LR (Y i) (LR (X i) α)) := fun i => cLR hα _ _
  have cB : ∀ i, HasCompactSupport (LR (Y i) (LR (X i) α)) := fun i => FlowIntegrationByParts.cs_LR (FlowIntegrationByParts.cs_LR ca _) _
  have e1 : (fun h => ds c X Y lam α h * u h) = fun h => ∑ i, c i * (LR (Y i) (LR (X i) α) h * u h) - lam * (α h * u h) :=
    funext fun h => by simp only [ds, sub_mul, Finset.sum_mul, mul_assoc]
  have e2 : (fun h => α h * (∑ i, c i * LR (X i) (LR (Y i) u) h - lam * u h)) =
      fun h => ∑ i, c i * (α h * LR (X i) (LR (Y i) u) h) - lam * (α h * u h) := funext fun h => by
    simp only [mul_sub, Finset.mul_sum, mul_left_comm (α h)]
  rw [e1, e2, FlowIntegrationByParts.sum_int c lam (fun i => FlowIntegrationByParts.integ (sB i) (cB i) cu) (FlowIntegrationByParts.integ cα ca cu),
    FlowIntegrationByParts.sum_int c lam (fun i => FlowIntegrationByParts.integ cα ca (cW i)) (FlowIntegrationByParts.integ cα ca cu)]
  simp only [FlowIntegrationByParts.integral_lieDeriv_lieDeriv_mul GT.calc hα ca su]
theorem integral_translate_eigenfunction_eq_zero (hA : AdInv c X Y) (hα : SmoothG α) (ca : HasCompactSupport α) {v : G2 𝕜 → ℂ} (sv : Sm2 v)
    (eig : ∀ h, ∑ i, c i * LR (X i) (LR (Y i) v) h = lam * v h) (y : G2 𝕜) :
    ∫ h, ds c X Y lam α h * v (h * y) ∂μ = 0 := by
  have e := integral_mul_right_eq_self (μ := μ) (fun h => ds c X Y lam α (h * y⁻¹) * v h) y
  simp only [mul_inv_cancel_right] at e
  rw [e]
  simp only [← ds_comp_mul_right hA hα]
  have cy : HasCompactSupport fun h => α (h * y⁻¹) := ca.comp_homeomorph (Homeomorph.mulRight y⁻¹)
  rw [integral_second_order_operator_by_parts (smooth_mul_right hα _) cy sv]
  simp [eig]
end orth
section main
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
structure Plc (j : G2 𝕜 →* AdelicGLTwo₄ K) (e : MatrixGroupCalculus.MM 𝕜 → ArchimedeanMatrixAlgebra₂ K 2) : Prop where
  cont : Continuous j
  gi : ∀ h, j h = ((j h).1, 1)
  cd : ContDiff ℝ ∞ e
  re : ∀ h : G2 𝕜, rI (j h).1 = e h.val
  sp : ∀ x : ArchimedeanGL₃ K 2, ∃ (x' : AdelicGLTwo₄ K) (y : G2 𝕜), ∀ h, j h * (x, 1) = x' * j (h * y)
variable {j : G2 𝕜 →* AdelicGLTwo₄ K} {e : MatrixGroupCalculus.MM 𝕜 → ArchimedeanMatrixAlgebra₂ K 2}
theorem contDiffTwoAlong_of_smooth (P : Plc j e) {ψ : AdelicGLTwo₄ K → ℂ} (hs : RankinSelbergTheory.Sm ψ) : ContDiffTwoAlong j ψ := fun g => by
  refine ⟨fun x => lc ψ g (e x), ((hs g).comp P.cd.contDiffOn fun x hx => ?_).of_le (by norm_cast), fun h => ?_⟩
  · exact ⟨(j (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx)).1, P.re _⟩
  · show ψ (g * j h) = lc ψ g (e h.val)
    rw [← P.re, L2.localChart_archimedeanMatrix, ← P.gi]
theorem sum_rightLieDeriv_eq_secondOrderOperator {ι : Type} [Fintype ι] (c : ι → ℂ) (X Y : ι → M2 𝕜) (j : G2 𝕜 →* AdelicGLTwo₄ K) (ψ : AdelicGLTwo₄ K → ℂ) (g : AdelicGLTwo₄ K) (h : G2 𝕜) :
    ∑ i, c i * LR (X i) (LR (Y i) fun h => ψ (g * j h)) h = DD j c X Y ψ (g * j h) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FlowIntegrationByParts.lr_eq j g (Y i) ψ, FlowIntegrationByParts.lr_eq j g (X i)]
variable {ι : Type} [Fintype ι] {c : ι → ℂ} {X Y : ι → M2 𝕜} {lam : ℂ}
theorem convolution_eigenfunction [MeasurableSpace (G2 𝕜)] [BorelSpace (G2 𝕜)] [SecondCountableTopology (G2 𝕜)] (μ : Measure (G2 𝕜))
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [SFinite μ] (P : Plc j e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν]
    {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} (t : (glL (RP K) (CP K) 2).Test a) {φ : AdelicGLTwo₄ K → ℂ} (hφ : Continuous φ) (hA : AdInv c X Y)
    (h2 : ContDiffTwoAlong j φ) (hD : ∀ g, DD j c X Y φ g = lam * φ g) (hψ : ContDiffTwoAlong j (GT.cv ν a φ)) (g : AdelicGLTwo₄ K) :
    DD j c X Y (GT.cv ν a φ) g = lam * GT.cv ν a φ g := by
  have H := GT.calc 𝕜
  set u : G2 𝕜 → ℂ := fun h => GT.cv ν a φ (g * j h) with hu
  have su : Sm2 u := hψ g
  have cu : Continuous u := (H.2.1 u 0 0 su).1
  have F1 := FlowIntegrationByParts.vanish (ν := μ) (F := fun h => ∑ i, c i * LR (X i) (LR (Y i) u) h - lam * u h)
    ((continuous_finsetSum _ fun i _ => continuous_const.mul (H.2.1 u (X i) (Y i) su).2.2.1).sub
      (continuous_const.mul cu)) fun α hα ca => by
    rw [← integral_second_order_operator_by_parts hα ca su]
    have cA : Continuous (ds c X Y lam α) := continuous_casimirSubEigenvalue hα
    have sA : HasCompactSupport (ds c X Y lam α) := hasCompactSupport_ds ca
    let f : G2 𝕜 → ArchimedeanGL₃ K 2 → ℂ := fun h x => ds c X Y lam α h * (a (rI x) * φ (g * j h * (x, 1)))
    have e1 : ∀ h, ds c X Y lam α h * u h = ∫ x, f h x ∂ν := fun h => by
      simp only [f, integral_const_mul]
      rfl
    have ci : Integrable (Function.uncurry f) (μ.prod ν) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (cA.comp continuous_fst).mul ((Continuous.comp t.cont continuous_snd).mul
          (hφ.comp ((continuous_const.mul (P.cont.comp continuous_fst)).mul (continuous_snd.prodMk continuous_const))))
      · refine HasCompactSupport.of_support_subset_isCompact (sA.prod t.2) fun p hp => ?_
        have : f p.1 p.2 ≠ 0 := hp
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul this),
          subset_tsupport (fun g => a ((glL (RP K) (CP K) 2).r g)) (left_ne_zero_of_mul (right_ne_zero_of_mul this))⟩
    simp only [e1]
    rw [integral_integral_swap ci]
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
    obtain ⟨x', y, hs⟩ := P.sp x
    have eg : ∀ h, f h x = a (rI x) * (ds c X Y lam α h * φ (g * x' * j (h * y))) := fun h => by
      simp only [f, mul_assoc, hs, mul_left_comm]
    simp only [eg, integral_const_mul]
    rw [integral_translate_eigenfunction_eq_zero (v := fun h => φ (g * x' * j h)) hA hα ca (h2 _) (fun h => by rw [sum_rightLieDeriv_eq_secondOrderOperator, hD]) y, mul_zero]
  have d1 : ∑ i, c i * LR (X i) (LR (Y i) u) 1 = DD j c X Y (GT.cv ν a φ) (g * j 1) := sum_rightLieDeriv_eq_secondOrderOperator c X Y j (GT.cv ν a φ) g 1
  have u1 : u 1 = GT.cv ν a φ g := by simp [hu]
  rw [map_one, mul_one] at d1
  rw [← d1, ← u1]
  exact sub_eq_zero.1 F1
open scoped LocalHarmonicAnalysis.Lr in
theorem inheritsInvariantEigenvalues_cv (P : Plc j e) {φ : AdelicGLTwo₄ K → ℂ} (ν : Measure (ArchimedeanGL₃ K 2)) {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} (hφ : Continuous φ) [ν.IsHaarMeasure]
    (t : (glL (RP K) (CP K) 2).Test a) (hs : RankinSelbergTheory.Sm (GT.cv ν a φ)) : InheritsInvariantEigenvalues j φ (GT.cv ν a φ) := by
  intro ι _ c X Y lam hA h2 hD
  have eo := LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG (𝕜 := 𝕜) (n := 2)
  have : SecondCountableTopology (G2 𝕜) := eo.isInducing.secondCountableTopology
  have : LocallyCompactSpace (G2 𝕜) := eo.locallyCompactSpace
  exact ⟨contDiffTwoAlong_of_smooth P hs, convolution_eigenfunction (LocalHarmonicAnalysis.Lr.A.νG (n := 2) Measure.addHaar) P ν t hφ hA h2 hD (contDiffTwoAlong_of_smooth P hs)⟩
end main
end GT.ConjugationInvariantBump₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.ConjugationInvariantBump₂
open AutomorphicRepresentationsGL RankinSelbergTheory SymplecticTransfer
variable {K : Type} [Field K] [NumberField K]
theorem contDiff_matrix_of₃ {𝕜 : Type} [RCLike 𝕜] : ContDiff ℝ ∞ (Matrix.of : MatrixGroupCalculus.MM 𝕜 → M2 𝕜) :=
  (LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).toLinearMap :
    MatrixGroupCalculus.MM 𝕜 →ₗ[ℝ] M2 𝕜)).contDiff
def eR (w : RP K) (x : MatrixGroupCalculus.MM ℝ) : ArchimedeanMatrixAlgebra₂ K 2 := (Function.update 1 w (Matrix.of x), 1)
def eC (w : CP K) (x : MatrixGroupCalculus.MM ℂ) : ArchimedeanMatrixAlgebra₂ K 2 := (1, Function.update 1 w (Matrix.of x))
theorem plR (w : RP K) : Plc (jR (ι := Fin 2) w) (eR w) where
  cont := LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w
  gi h := Prod.ext rfl rfl
  cd := ((contDiff_update ∞ 1 w).comp contDiff_matrix_of₃).prodMk contDiff_const
  re h := Prod.ext (funext fun w' => by
      by_cases e : w' = w
      · subst e; simp [jR, eR, rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]; rfl
      · simp [jR, eR, rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e]) (funext fun w' => by simp [jR, eR, rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL])
  sp x := ⟨((Function.update x.1 w 1, x.2), 1), x.1 w, fun h => Prod.ext (Prod.ext (funext fun w' => by
      by_cases e : w' = w
      · subst e; simp [jR]
      · simp [jR, e]) (funext fun w' => by simp [jR])) (by simp [jR])⟩
theorem plC (w : CP K) : Plc (jC (ι := Fin 2) w) (eC w) where
  cont := LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w
  gi h := Prod.ext rfl rfl
  cd := contDiff_const.prodMk ((contDiff_update ∞ 1 w).comp contDiff_matrix_of₃)
  re h := Prod.ext (funext fun w' => by simp [jC, eC, rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]) (funext fun w' => by
      by_cases e : w' = w
      · subst e; simp [jC, eC, rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]; rfl
      · simp [jC, eC, rI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e])
  sp x := ⟨((x.1, Function.update x.2 w 1), 1), x.2 w, fun h => Prod.ext (Prod.ext (funext fun w' => by simp [jC])
    (funext fun w' => by
      by_cases e : w' = w
      · subst e; simp [jC]
      · simp [jC, e])) (by simp [jC])⟩
end GT.ConjugationInvariantBump₂
namespace GT
open AutomorphicRepresentationsGL RankinSelbergTheory SymplecticTransfer ConjugationInvariantBump₂
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
theorem bump : Bump := by
  intro K _ _ φ hφ h0
  obtain ⟨g₀, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  let ν : Measure (ArchimedeanGL₃ K 2) := Measure.haar
  set z := conj (φ g₀) with hz
  have cf : Continuous fun x : ArchimedeanGL₃ K 2 => (z * φ (g₀ * (x, 1))).re :=
    Complex.continuous_re.comp (continuous_const.mul (c_pt hφ g₀))
  have m1 : (0 : ℝ) < (z * φ (g₀ * ((1 : ArchimedeanGL₃ K 2), 1))).re := by
    have : g₀ * (((1 : ArchimedeanGL₃ K 2), 1) : AdelicGLTwo₄ K) = g₀ := mul_one g₀
    rw [this, hz, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_pos.2 hg
  obtain ⟨ε, ε0, t, hU, -⟩ := ex_bump (K := K) ((isOpen_lt continuous_const cf).mem_nhds m1)
  refine ⟨ν, bf ε, inferInstance, t, fun e => ?_, ⟨fun v ι _ c g => sum_translate_convolution_eq_zero ν t hφ v ι c g, fun w k hk c h g => ?_,
    fun w k hk c h g => ?_⟩⟩
  · have e0 : ∫ x, bf ε (rI x) * φ (g₀ * (x, 1)) ∂ν = 0 := congrFun e g₀
    have i0 := (integrable_convolution_integrand₆ ν t hφ g₀).const_mul z
    have e1 : ∫ x, (z * (bf ε (rI x) * φ (g₀ * (x, 1)))).re ∂ν = 0 := by
      have := Complex.reCLM.integral_comp_comm i0
      rw [integral_const_mul, e0] at this
      simpa using this
    let s : ArchimedeanGL₃ K 2 → ℝ := fun x => (bf ε (rI x)).re
    have es : ∀ x, bf ε (rI x) = s x := fun x => by
      obtain ⟨r, -, h⟩ := exists_nonneg_real_eq_bump ε (rI x)
      simp [s, h]
    have cs : Continuous s := Complex.continuous_re.comp t.cont
    have e2 : ∀ x, (z * (bf ε (rI x) * φ (g₀ * (x, 1)))).re = s x * (z * φ (g₀ * (x, 1))).re := fun x => by
      rw [mul_left_comm, es, Complex.re_ofReal_mul]
    simp only [e2] at e1
    have sc : HasCompactSupport s := HasCompactSupport.comp_left (g := Complex.re) t.2 (by simp)
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := ν) (x := (1 : ArchimedeanGL₃ K 2))
      (f := fun x => s x * (z * φ (g₀ * (x, 1))).re) (cs.mul cf) sc.mul_right (fun x => ?_) ?_).ne' e1
    · obtain ⟨r, r0, h⟩ := exists_nonneg_real_eq_bump ε (rI x)
      by_cases hx : bf ε (rI x) = 0
      · simp [s, hx]
      · exact mul_nonneg (by simpa [s, h] using r0) (hU x (lt_of_bump_ne_zero ε0 hx)).le
    · have : s 1 = 1 := by simp [s, map_one, bump_apply_one]
      simpa [this] using m1.ne'
  · exact cv_mul_eq_of_eigenfunction ν (iK_jR_of_mem_KU w hk) t (bump_conj (iK_jR_of_mem_KU w hk) ε) hφ h g
  · exact cv_mul_eq_of_eigenfunction ν (iK_jC_of_mem_KU w hk) t (bump_conj (iK_jC_of_mem_KU w hk) ε) hφ h g
theorem smoothingInheritsProperties_holds : SmoothingInheritsProperties := fun K _ _ φ ν a hφ hν t hs =>
  ⟨fun w => ConjugationInvariantBump₂.inheritsInvariantEigenvalues_cv (ConjugationInvariantBump₂.plR w) ν hφ t hs, fun w => ConjugationInvariantBump₂.inheritsInvariantEigenvalues_cv (ConjugationInvariantBump₂.plC w) ν hφ t hs⟩
end GT
end
end
