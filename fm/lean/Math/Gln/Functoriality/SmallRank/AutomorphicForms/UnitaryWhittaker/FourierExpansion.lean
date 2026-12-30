import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.SiegelSetsEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.SmoothVectors
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG matL mL pF pI)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] UnitaryWhittaker.SmoothedVectors.linearOrderIndexG
abbrev ArchimedeanMatrixG (E : Type) [Field E] (n : ℕ) := OddUnitaryIndex n → OddUnitaryIndex n → ArchimedeanCompletionProduct E
abbrev Sv (E : Type) [Field E] (n : ℕ) := Fin n → ArchimedeanCompletionProduct E
def iv (s : Sv E n) : AdelicVector₂ E n := fun i => (s i, 0)
theorem archimedeanVectorInclusion_add (s t : Sv E n) : iv (s + t) = iv s + iv t := funext fun i => by simp [iv]
theorem iv_map_zero : iv (0 : Sv E n) = 0 := funext fun i => rfl
theorem cz_iv_smul_iv_smul_eq_zero (s : Sv E n) (σ τ : ℝ) : cz (iv (σ • s)) (iv (τ • s)) = 0 := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have e : star ((τ • s) i) * (σ • s) j = star ((σ • s) i) * (τ • s) j := by
    simp only [Pi.smul_apply, star_smul, star_trivial, smul_mul_smul_comm, mul_comm σ τ]
  have e' : vecMulVec (star (iv (τ • s))) (iv (σ • s)) i j = vecMulVec (star (iv (σ • s))) (iv (τ • s)) i j := by
    simp only [vecMulVec_apply, Pi.star_apply, iv]
    exact Prod.ext e (by simp)
  simp [cz, Matrix.sub_apply, e']
theorem siegelUnipotent_zero₃ {A : Type} [CommRing A] [StarRing A] : UnitaryLift.nH (0 : Skew n A) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  show fromBlocks 1 (0 : Matrix _ _ A) 0 1 = 1
  simp
def eY (g : AdelicOddUnitary E n) (s : Sv E n) (τ : ℝ) : AdelicOddUnitary E n := g⁻¹ * uX (iv (τ • s)) * g
theorem eY_mul_eq_add (g : AdelicOddUnitary E n) (s : Sv E n) (σ τ : ℝ) : eY g s σ * eY g s τ = eY g s (σ + τ) := by
  have : uX (iv (σ • s)) * uX (iv (τ • s)) = uX (iv ((σ + τ) • s)) := by
    rw [heisenbergSection_mul, cz_iv_smul_iv_smul_eq_zero, siegelUnipotent_zero₃, map_one, one_mul, add_smul, archimedeanVectorInclusion_add]
  simp only [eY, ← this]
  group
theorem oneParameterSubgroup_zero (g : AdelicOddUnitary E n) (s : Sv E n) : eY g s 0 = 1 := by
  simp [eY, iv_map_zero, heisenbergSection_zero]
theorem eY_inv_eq_neg (g : AdelicOddUnitary E n) (s : Sv E n) (τ : ℝ) : (eY g s τ)⁻¹ = eY g s (-τ) :=
  inv_eq_of_mul_eq_one_right (by rw [eY_mul_eq_add, add_neg_cancel, oneParameterSubgroup_zero])
theorem eY_mul_comm (g : AdelicOddUnitary E n) (s : Sv E n) (σ τ : ℝ) : eY g s σ * eY g s τ = eY g s τ * eY g s σ := by
  rw [eY_mul_eq_add, eY_mul_eq_add, add_comm]
theorem continuous_eY (g : AdelicOddUnitary E n) (s : Sv E n) : Continuous (eY g s) := by
  refine (continuous_const.mul (continuous_uX.comp ?_)).mul continuous_const
  refine continuous_pi fun i => ?_
  show Continuous fun τ : ℝ => ((τ • s i : ArchimedeanCompletionProduct E), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  fun_prop
def UnipotentTangentMatrix (s : Sv E n) : ArchimedeanMatrixG E n := (fromBlocks 0 (fromRows (replicateCol Unit (-star s)) 0)
    (fromCols (0 : Matrix Unit (Fin n) (ArchimedeanCompletionProduct E)) (replicateRow Unit s)) 0 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (ArchimedeanCompletionProduct E))
def N2 (s : Sv E n) : ArchimedeanMatrixG E n := (fromBlocks (fromBlocks 0 (-((⅟(2 : AdeleRingProduct E)).1 • vecMulVec (star s) s)) 0 0) 0 0 0 :
  Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (ArchimedeanCompletionProduct E))
theorem unipotent_matrix_eq_quadratic (s : Sv E n) (τ : ℝ) : matL (uX (iv (τ • s)) : AdelicOddUnitary E n).1 =
    matL (1 : GL (OddUnitaryIndex n) (AdeleRingProduct E)) + τ • UnipotentTangentMatrix s + τ ^ 2 • N2 s := by
  funext a b
  show ((UnitaryLift.mat (uG (iv (τ • s)) (bX (iv (τ • s))) (bX_add_conjTranspose _)) a b : AdeleRingProduct E)).1 = _
  rw [mat_heisenbergElement]
  show _ = matL (1 : GL (OddUnitaryIndex n) (AdeleRingProduct E)) a b + τ • UnipotentTangentMatrix s a b + τ ^ 2 • N2 s a b
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;>
    simp [matL, UnipotentTangentMatrix, N2, bX, iv, vecMulVec_apply, one_apply, star_smul, apply_ite Prod.fst, pow_two, mul_smul]
theorem hasDerivAt_unipotent_matrix (s : Sv E n) : HasDerivAt (fun τ : ℝ => matL (uX (iv (τ • s)) : AdelicOddUnitary E n).1) (UnipotentTangentMatrix s) 0 := by
  simp only [unipotent_matrix_eq_quadratic]
  have := (((hasDerivAt_id (0 : ℝ)).smul_const (UnipotentTangentMatrix s)).const_add (matL (1 : GL (OddUnitaryIndex n) (AdeleRingProduct E)))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (N2 s))
  exact this.congr_deriv (by simp)
theorem mL_mul_assoc (A B C : ArchimedeanMatrixG E n) : mL (mL A B) C = mL A (mL B C) := Matrix.mul_assoc (of A) (of B) (of C)
def Tm (A B : ArchimedeanMatrixG E n) : ArchimedeanMatrixG E n →ₗ[ℝ] ArchimedeanMatrixG E n where
  toFun Q := mL (mL A Q) B
  map_add' Q Q' := by
    show (of A * (of Q + of Q')) * of B = of A * of Q * of B + of A * of Q' * of B
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Q := by
    show (of A * (c • of Q)) * of B = c • (of A * of Q * of B)
    rw [Matrix.mul_smul, Matrix.smul_mul]
def ConjugatedNilpotentDirection (g : AdelicOddUnitary E n) (s : Sv E n) : ArchimedeanMatrixG E n := mL (mL (matL g⁻¹.1) (UnipotentTangentMatrix s)) (matL g.1)
theorem archimedeanMatrix_oneParameterSubgroup_mul (g : AdelicOddUnitary E n) (s : Sv E n) (τ : ℝ) (x : AdelicOddUnitary E n) :
    matL (eY g s τ * x).1 = Tm (matL g⁻¹.1) (matL (g * x).1) (matL (uX (iv (τ • s)) : AdelicOddUnitary E n).1) := by
  have : eY g s τ * x = g⁻¹ * uX (iv (τ • s)) * (g * x) := by simp only [eY, mul_assoc]
  rw [this, Subgroup.coe_mul, Subgroup.coe_mul, LocalHarmonicAnalysis.FlathNumberField.archimedeanMatrix_mul₂, LocalHarmonicAnalysis.FlathNumberField.archimedeanMatrix_mul₂]
  rfl
theorem P_deriv (g : AdelicOddUnitary E n) (s : Sv E n) (x : AdelicOddUnitary E n) :
    HasDerivAt (fun τ : ℝ => matL ((eY g s τ)⁻¹ * x).1) (-(mL (ConjugatedNilpotentDirection g s) (matL x.1))) 0 := by
  have Qd : HasDerivAt (fun τ : ℝ => matL (uX (iv (τ • s)) : AdelicOddUnitary E n).1) (UnipotentTangentMatrix s) (-0) := by simpa using hasDerivAt_unipotent_matrix s
  have h := (Qd.scomp (0 : ℝ) (hasDerivAt_neg 0))
  have h2 := (LinearMap.toContinuousLinearMap (Tm (matL g⁻¹.1) (matL (g * x).1))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have e1 : (fun τ : ℝ => matL ((eY g s τ)⁻¹ * x).1) = (LinearMap.toContinuousLinearMap (Tm (matL g⁻¹.1) (matL (g * x).1))) ∘
      ((fun τ : ℝ => matL (uX (iv (τ • s)) : AdelicOddUnitary E n).1) ∘ fun τ => -τ) := funext fun τ => by
    rw [eY_inv_eq_neg, archimedeanMatrix_oneParameterSubgroup_mul]; rfl
  have e2 : -(mL (ConjugatedNilpotentDirection g s) (matL x.1)) = (LinearMap.toContinuousLinearMap (Tm (matL g⁻¹.1) (matL (g * x).1))) ((-1 : ℝ) • UnipotentTangentMatrix s) := by
    have : (LinearMap.toContinuousLinearMap (Tm (matL g⁻¹.1) (matL (g * x).1))) ((-1 : ℝ) • UnipotentTangentMatrix s) =
        (-1 : ℝ) • Tm (matL g⁻¹.1) (matL (g * x).1) (UnipotentTangentMatrix s) := map_smul (Tm (matL g⁻¹.1) (matL (g * x).1)) (-1 : ℝ) (UnipotentTangentMatrix s)
    rw [this, neg_smul, one_smul]
    simp only [ConjugatedNilpotentDirection, Tm, LinearMap.coe_mk, AddHom.coe_mk, mL_mul_assoc, Subgroup.coe_mul, LocalHarmonicAnalysis.FlathNumberField.archimedeanMatrix_mul₂]
  rw [e1, e2]
  exact h2
theorem pF_uX_iv_eq_one (s : Sv E n) : pF (uX (iv s) : AdelicOddUnitary E n).1 = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((UnitaryLift.mat (uG (iv s) (bX (iv s)) (bX_add_conjTranspose _)) a b : AdeleRingProduct E)).2 = (1 : Matrix _ _ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b
  rw [mat_heisenbergElement]
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;>
    simp [bX, iv, vecMulVec_apply, one_apply, apply_ite Prod.snd]
theorem pF_eY_eq_one (g : AdelicOddUnitary E n) (s : Sv E n) (τ : ℝ) : pF (eY g s τ).1 = 1 := by
  simp [eY, pF_uX_iv_eq_one]
def rightInvariantDerivative (a : ArchimedeanMatrixG E n → ℂ) (Y X : ArchimedeanMatrixG E n) : ℂ := fderiv ℝ a X (mL Y X)
def TestFunctionDerivative₂ (a : ArchimedeanMatrixG E n → ℂ) (b : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ) (Y : ArchimedeanMatrixG E n) (x : AdelicOddUnitary E n) : ℂ := rightInvariantDerivative a Y (matL x.1) * b (pF x.1)
section
variable {a : ArchimedeanMatrixG E n → ℂ} {b : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ} {α : AdelicOddUnitary E n → ℂ}
theorem deriv0 (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (e : ∀ g : AdelicOddUnitary E n, α g = a (matL g.1) * b (pF g.1)) (g : AdelicOddUnitary E n)
    (s : Sv E n) (x : AdelicOddUnitary E n) : HasDerivAt (fun τ : ℝ => α ((eY g s τ)⁻¹ * x)) (-TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s) x) 0 := by
  have P := P_deriv g s x
  have e0 : matL ((eY g s 0)⁻¹ * x).1 = matL x.1 := by simp [oneParameterSubgroup_zero]
  have ad : HasFDerivAt a (fderiv ℝ a (matL x.1)) (matL ((eY g s 0)⁻¹ * x).1) := by
    rw [e0]
    exact (ha.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h := (ad.comp_hasDerivAt (0 : ℝ) P).mul_const (b (pF x.1))
  have f_eq : (fun τ : ℝ => α ((eY g s τ)⁻¹ * x)) =
      fun y => (a ∘ fun τ : ℝ => matL ((eY g s τ)⁻¹ * x).1) y * b (pF x.1) := funext fun τ => by
    rw [e]
    simp [pF_eY_eq_one]
  have d_eq : -TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s) x = (fderiv ℝ a (matL x.1)) (-(mL (ConjugatedNilpotentDirection g s) (matL x.1))) * b (pF x.1) := by
    simp only [TestFunctionDerivative₂, rightInvariantDerivative, map_neg, neg_mul]
  rw [f_eq, d_eq]
  exact h
theorem derivT (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (e : ∀ g : AdelicOddUnitary E n, α g = a (matL g.1) * b (pF g.1)) (g : AdelicOddUnitary E n)
    (s : Sv E n) (x : AdelicOddUnitary E n) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ => α ((eY g s τ)⁻¹ * x)) (-TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s) ((eY g s τ₀)⁻¹ * x)) τ₀ := by
  have h := deriv0 ha e g s ((eY g s τ₀)⁻¹ * x)
  have h2 := HasDerivAt.comp_sub_const (f := fun τ : ℝ => α ((eY g s τ)⁻¹ * ((eY g s τ₀)⁻¹ * x))) τ₀ τ₀ (by simpa using h)
  have e2 : (fun τ : ℝ => α ((eY g s τ)⁻¹ * x)) =
      fun τ => (fun τ' : ℝ => α ((eY g s τ')⁻¹ * ((eY g s τ₀)⁻¹ * x))) (τ - τ₀) := funext fun τ => by
    beta_reduce
    rw [← mul_assoc, ← _root_.mul_inv_rev, eY_mul_eq_add]
    simp
  rw [e2]
  exact h2
end
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding LocalHarmonicAnalysis.CuspFormDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG matL mL pF pI)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] UnitaryWhittaker.SmoothedVectors.linearOrderIndexG
variable {a : ArchimedeanMatrixG E n → ℂ} {b : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ} {α : AdelicOddUnitary E n → ℂ}
theorem contDiff_dY (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (Y : ArchimedeanMatrixG E n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rightInvariantDerivative a Y) :=
  (ha.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply (LocalHarmonicAnalysis.FlathNumberField.lL Y).contDiff
theorem isGen_testFunctionDerivative (hs : HasCompactSupport α) (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hb : IsLocallyConstant b)
    (e : ∀ g : AdelicOddUnitary E n, α g = a (matL g.1) * b (pF g.1)) (g : AdelicOddUnitary E n) (s : Sv E n) :
    UnitaryCuspidalDecay.IsGen (S := OddFormMatrix n (AdeleRingProduct E)) (TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s)) := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact hs fun x hx => ?_, _, b, contDiff_dY ha _, hb, fun _ => rfl⟩
  by_contra hc
  have t : Tendsto (fun τ : ℝ => (eY g s τ)⁻¹ * x) (𝓝 0) (𝓝 x) := by
    have : Continuous fun τ : ℝ => (eY g s τ)⁻¹ * x := ((continuous_eY g s).inv).mul continuous_const
    have h0 := this.tendsto 0
    simp only [oneParameterSubgroup_zero, inv_one, one_mul] at h0
    exact h0
  have ev : (fun τ : ℝ => α ((eY g s τ)⁻¹ * x)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [t ((isClosed_tsupport α).isOpen_compl.mem_nhds hc)] with τ hτ
    exact image_eq_zero_of_notMem_tsupport hτ
  have d := (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ev
  have := (deriv0 ha e g s x).unique d
  exact hx (neg_eq_zero.1 this)
structure LocallyIntegrableOnGroup (μ : Measure (AdelicOddUnitary E n)) (v : AdelicOddUnitary E n → ℂ) : Prop where
  meas : Measurable v
  loc : ∀ K, IsCompact K → ∀ x, ∫⁻ y in K, ‖v (x * y)‖ₑ ∂μ ≠ ⊤
variable {μ : Measure (AdelicOddUnitary E n)} [μ.IsHaarMeasure] {v : AdelicOddUnitary E n → ℂ}
theorem LocallyIntegrableOnGroup.ind (h : LocallyIntegrableOnGroup μ v) {K : Set (AdelicOddUnitary E n)} (hK : IsCompact K) (x) :
    Integrable (K.indicator fun z => ‖v (x * z)‖) μ := by
  refine IntegrableOn.integrable_indicator ⟨((h.meas.comp (measurable_const_mul x)).norm).aestronglyMeasurable, ?_⟩ hK.measurableSet
  rw [hasFiniteIntegral_iff_enorm]
  simpa using (h.loc K hK x).lt_top
theorem LocallyIntegrableOnGroup.int (h : LocallyIntegrableOnGroup μ v) {β : AdelicOddUnitary E n → ℂ} (bc : Continuous β) (bs : HasCompactSupport β) (x) :
    Integrable (fun z => β z * v (x * z)) μ := by
  obtain ⟨B, B0, hB⟩ := UnitaryHeckeSmoothing.test_bd bc bs
  refine ((h.ind bs x).const_mul B).mono' (bc.aestronglyMeasurable.mul (h.meas.comp (measurable_const_mul x)).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport β
  · rw [Set.indicator_of_mem hz, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, norm_zero]
    exact mul_nonneg B0 (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
theorem hasDerivAt_cv_eY_zero (h : LocallyIntegrableOnGroup μ v) (hs : HasCompactSupport α) (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hb : IsLocallyConstant b)
    (e : ∀ g : AdelicOddUnitary E n, α g = a (matL g.1) * b (pF g.1)) (g : AdelicOddUnitary E n) (s : Sv E n) (x : AdelicOddUnitary E n) :
    HasDerivAt (fun τ : ℝ => cv μ α v (x * eY g s τ)) (-cv μ (TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s)) v x) 0 := by
  have ac : Continuous α := UnitaryCuspidalDecay.IsGen.cont (S := OddFormMatrix n (AdeleRingProduct E)) ⟨hs, a, b, ha, hb, e⟩
  have G := isGen_testFunctionDerivative hs ha hb e g s
  have dc : Continuous (TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s)) := UnitaryCuspidalDecay.IsGen.cont (S := OddFormMatrix n (AdeleRingProduct E)) G
  have ec := continuous_eY g s
  obtain ⟨B, B0, hB⟩ := UnitaryHeckeSmoothing.test_bd dc G.1
  set K : Set (AdelicOddUnitary E n) := (fun p : ℝ × AdelicOddUnitary E n => eY g s p.1 * p.2) '' (Set.Icc (-1) 1 ×ˢ tsupport (TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s))) with hKd
  have hK : IsCompact K := (isCompact_Icc.prod G.1).image ((ec.comp continuous_fst).mul continuous_snd)
  have vm := (h.meas.comp (measurable_const_mul x)).aestronglyMeasurable (μ := μ)
  have am : ∀ τ : ℝ, AEStronglyMeasurable (fun z => α ((eY g s τ)⁻¹ * z) * v (x * z)) μ := fun τ =>
    (ac.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul vm
  simp only [convolution_mul_right]
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Set.Ioo (-1) 1)
    (F := fun (τ : ℝ) z => α ((eY g s τ)⁻¹ * z) * v (x * z))
    (F' := fun (τ : ℝ) z => -TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s) ((eY g s τ)⁻¹ * z) * v (x * z)) (x₀ := 0)
    (bound := fun z => B * K.indicator (fun z => ‖v (x * z)‖) z) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (.of_forall am) ?_ ?_ (.of_forall fun z τ hτ => ?_) ((h.ind hK x).const_mul B) (.of_forall fun z τ hτ => ?_)
  · refine this.2.congr_deriv ?_
    simp only [oneParameterSubgroup_zero, inv_one, one_mul, neg_mul, integral_neg]
    rfl
  · simp only [oneParameterSubgroup_zero, inv_one, one_mul]
    exact h.int ac hs x
  · exact ((dc.comp (continuous_const.mul continuous_id)).neg).aestronglyMeasurable.mul vm
  · rw [norm_mul, norm_neg]
    by_cases hz : (eY g s τ)⁻¹ * z ∈ tsupport (TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s))
    · have : z ∈ K := ⟨(τ, _), ⟨⟨hτ.1.le, hτ.2.le⟩, hz⟩, by simp⟩
      rw [Set.indicator_of_mem this]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, zero_mul]
      exact mul_nonneg B0 (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · exact (derivT ha e g s z τ).mul_const _
theorem hasDerivAt_convolution₂ (h : LocallyIntegrableOnGroup μ v) (hs : HasCompactSupport α) (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hb : IsLocallyConstant b)
    (e : ∀ g : AdelicOddUnitary E n, α g = a (matL g.1) * b (pF g.1)) (g : AdelicOddUnitary E n) (s : Sv E n) (x : AdelicOddUnitary E n) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ => cv μ α v (x * eY g s τ)) (-cv μ (TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection g s)) v (x * eY g s τ₀)) τ₀ := by
  have h1 := hasDerivAt_cv_eY_zero h hs ha hb e g s (x * eY g s τ₀)
  have h2 := HasDerivAt.comp_sub_const (f := fun τ : ℝ => cv μ α v (x * eY g s τ₀ * eY g s τ)) τ₀ τ₀ (by simpa using h1)
  have e2 : (fun τ : ℝ => cv μ α v (x * eY g s τ)) = fun τ => (fun τ' : ℝ => cv μ α v (x * eY g s τ₀ * eY g s τ')) (τ - τ₀) :=
    funext fun τ => by
      beta_reduce
      rw [mul_assoc, eY_mul_eq_add]
      simp
  rw [e2]
  exact h2
theorem iter_deriv {f f' : AdelicOddUnitary E n → ℂ} {g : AdelicOddUnitary E n} {s : Sv E n}
    (h : ∀ x τ₀, HasDerivAt (fun τ : ℝ => f (x * eY g s τ)) (f' (x * eY g s τ₀)) τ₀) (N : ℕ) :
    ∀ x τ₀, HasDerivAt (fun τ : ℝ => ((DifferenceOperator (eY g s 1) ^ N) f) (x * eY g s τ)) (((DifferenceOperator (eY g s 1) ^ N) f') (x * eY g s τ₀)) τ₀ := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    intro x τ₀
    have c : ∀ τ, x * eY g s τ * eY g s 1 = x * eY g s 1 * eY g s τ := fun τ => by
      rw [mul_assoc, eY_mul_comm, mul_assoc]
    simp only [pow_succ', Module.End.mul_apply, differenceOperator_apply, c]
    exact (ih _ τ₀).sub (ih x τ₀)
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding LocalHarmonicAnalysis.CuspFormDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG matL mL pF pI)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] UnitaryWhittaker.SmoothedVectors.linearOrderIndexG
def DirectionsSpanFiniteDimensional (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : ℕ) (p : Fin d → AdelicOddUnitary E n × Sv E n)
    (c : Fin d → ArchimedeanMatrixG E n →L[ℝ] ℝ) : Prop := ∀ g s, ConjugatedNilpotentDirection g s = ∑ i, c i (ConjugatedNilpotentDirection g s) • ConjugatedNilpotentDirection (p i).1 (p i).2
theorem span_data : ∃ d p c, DirectionsSpanFiniteDimensional E n d p c := by
  classical
  set S := Set.range (fun p : AdelicOddUnitary E n × Sv E n => ConjugatedNilpotentDirection p.1 p.2) with hS
  obtain ⟨b, hbS, hsp, hli⟩ := exists_linearIndependent ℝ S
  have : Finite b := hli.finite
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hb : ∀ i : Fin d, ∃ p : AdelicOddUnitary E n × Sv E n, ConjugatedNilpotentDirection p.1 p.2 = (e.symm i).1 := fun i => hbS (e.symm i).2
  choose p hp using hb
  let bas := (Module.Basis.span hli).reindex e
  have ex := fun i => LinearMap.exists_extend (bas.coord i)
  choose f hf using ex
  refine ⟨d, p, fun i => LinearMap.toContinuousLinearMap (f i), fun g s => ?_⟩
  have hm : ConjugatedNilpotentDirection g s ∈ Submodule.span ℝ (Set.range ((↑) : b → ArchimedeanMatrixG E n)) := by
    rw [Subtype.range_coe, hsp]
    exact Submodule.subset_span ⟨(g, s), rfl⟩
  have := congrArg Subtype.val (bas.sum_repr ⟨_, hm⟩)
  rw [Submodule.coe_sum] at this
  refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Submodule.coe_smul, hp]
  congr 1
  · exact (congrFun (congrArg DFunLike.coe (hf i)) ⟨_, hm⟩).symm
  · simp [bas]
variable {μ : Measure (AdelicOddUnitary E n)} [μ.IsHaarMeasure] {v : AdelicOddUnitary E n → ℂ}
theorem convolution_sum (h : LocallyIntegrableOnGroup μ v) {d : ℕ} {f : Fin d → AdelicOddUnitary E n → ℂ} (fc : ∀ i, Continuous (f i)) (fs : ∀ i, HasCompactSupport (f i))
    (w : Fin d → ℂ) (x) : cv μ (fun z => ∑ i, w i * f i z) v x = ∑ i, w i * cv μ (f i) v x := by
  simp only [cv, Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum _ fun i _ => (h.int (fc i) (fs i) x).const_mul _]
  simp only [integral_const_mul]
def MatrixRightMultiplication (X : ArchimedeanMatrixG E n) : ArchimedeanMatrixG E n →ₗ[ℝ] ArchimedeanMatrixG E n where
  toFun Y := mL Y X
  map_add' Y Y' := Matrix.add_mul (of Y) (of Y') (of X)
  map_smul' c Y := Matrix.smul_mul c (of Y) (of X)
theorem Da_linearCombination {d : ℕ} {a : ArchimedeanMatrixG E n → ℂ} {b : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ} {Y : ArchimedeanMatrixG E n} (r : Fin d → ℝ) (Z : Fin d → ArchimedeanMatrixG E n)
    (e : Y = ∑ i, r i • Z i) (x : AdelicOddUnitary E n) : TestFunctionDerivative₂ a b Y x = ∑ i, (r i : ℂ) * TestFunctionDerivative₂ a b (Z i) x := by
  have : rightInvariantDerivative a Y (matL x.1) = ∑ i, (r i : ℂ) * rightInvariantDerivative a (Z i) (matL x.1) := by
    have l : mL Y (matL x.1) = ∑ i, r i • mL (Z i) (matL x.1) := by
      show MatrixRightMultiplication _ Y = _
      rw [e, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul (MatrixRightMultiplication _) (r i) (Z i)
    simp only [rightInvariantDerivative, l, map_sum, map_smul, Complex.real_smul]
  simp only [TestFunctionDerivative₂, this, Finset.sum_mul, mul_assoc]
theorem seg {f f' : AdelicOddUnitary E n → ℂ} {g : AdelicOddUnitary E n} {s : Sv E n}
    (h : ∀ x τ₀, HasDerivAt (fun τ : ℝ => f (x * eY g s τ)) (f' (x * eY g s τ₀)) τ₀) (N : ℕ) {C : ℝ}
    (hC : ∀ y, ‖((DifferenceOperator (eY g s 1) ^ N) f') y‖ ≤ C) (x : AdelicOddUnitary E n) : ‖((DifferenceOperator (eY g s 1) ^ (N + 1)) f) x‖ ≤ C := by
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun τ : ℝ => ((DifferenceOperator (eY g s 1) ^ N) f) (x * eY g s τ))
    (f' := fun τ => ((DifferenceOperator (eY g s 1) ^ N) f') (x * eY g s τ)) (C := C)
    (fun τ _ => (iter_deriv h N x τ).hasDerivWithinAt) (fun τ _ => hC _)
  simpa only [pow_succ', Module.End.mul_apply, differenceOperator_apply, oneParameterSubgroup_zero, mul_one] using this
def IsUniformlySmoothBounded (φ : AdelicOddUnitary E n → ℂ) : Prop := ∀ N : ℕ, ∃ C, ∀ g s x, ‖((DifferenceOperator (eY g s 1) ^ N) φ) x‖ ≤ C * ‖ConjugatedNilpotentDirection g s‖ ^ N
theorem smoothBounded_gen (h : LocallyIntegrableOnGroup μ v) (hB : ∀ β, UnitaryCuspidalDecay.IsGen (S := OddFormMatrix n (AdeleRingProduct E)) β → ∃ C, ∀ x, ‖cv μ β v x‖ ≤ C) {d p c} (sd : DirectionsSpanFiniteDimensional E n d p c)
    (N : ℕ) : ∀ β, UnitaryCuspidalDecay.IsGen (S := OddFormMatrix n (AdeleRingProduct E)) β → ∃ C, ∀ g s x, ‖((DifferenceOperator (eY g s 1) ^ N) (cv μ β v)) x‖ ≤ C * ‖ConjugatedNilpotentDirection g s‖ ^ N := by
  induction N with
  | zero => exact fun β hβ => let ⟨C, hC⟩ := hB β hβ; ⟨C, fun g s x => by simpa using hC x⟩
  | succ N ih =>
    rintro β ⟨bs, a, b, ha, hb, e⟩
    have G := fun i : Fin d => isGen_testFunctionDerivative bs ha hb e (p i).1 (p i).2
    choose Cs hCs using fun i => ih _ (G i)
    refine ⟨∑ i, ‖c i‖ * |Cs i|, fun g s x => ?_⟩
    set Y := ConjugatedNilpotentDirection g s with hY
    have dd := fun i => UnitaryCuspidalDecay.IsGen.cont (S := OddFormMatrix n (AdeleRingProduct E)) (G i)
    have e1 : cv μ (TestFunctionDerivative₂ a b Y) v = ∑ i, ((c i Y : ℝ) : ℂ) • cv μ (TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection (p i).1 (p i).2)) v := funext fun z => by
      rw [show TestFunctionDerivative₂ a b Y = fun z => ∑ i, ((c i Y : ℝ) : ℂ) * TestFunctionDerivative₂ a b (ConjugatedNilpotentDirection (p i).1 (p i).2) z from
        funext (Da_linearCombination _ _ (sd g s)), convolution_sum h dd (fun i => (G i).1)]
      simp
    refine seg (f' := -cv μ (TestFunctionDerivative₂ a b Y) v) (fun x τ₀ => hasDerivAt_convolution₂ h bs ha hb e g s x τ₀) N (fun y => ?_) x
    rw [map_neg, e1, map_sum, Pi.neg_apply, norm_neg, Finset.sum_apply, pow_succ, ← mul_assoc, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
    have r1 : ‖c i Y‖ ≤ ‖c i‖ * ‖Y‖ := (c i).le_opNorm Y
    have r2 := (hCs i g s y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc _ ≤ (‖c i‖ * ‖Y‖) * (|Cs i| * ‖Y‖ ^ N) := mul_le_mul r1 r2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
theorem IsUniformlySmoothBounded.add {φ φ' : AdelicOddUnitary E n → ℂ} (h : IsUniformlySmoothBounded φ) (h' : IsUniformlySmoothBounded φ') : IsUniformlySmoothBounded (φ + φ') := fun N => by
  obtain ⟨C, hC⟩ := h N
  obtain ⟨C', hC'⟩ := h' N
  exact ⟨C + C', fun g s x => by
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC g s x) (hC' g s x))⟩
theorem IsUniformlySmoothBounded.smul {φ : AdelicOddUnitary E n → ℂ} (h : IsUniformlySmoothBounded φ) (w : ℂ) : IsUniformlySmoothBounded (w • φ) := fun N => by
  obtain ⟨C, hC⟩ := h N
  exact ⟨‖w‖ * C, fun g s x => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g s x) (norm_nonneg _)⟩
theorem IsUniformlySmoothBounded.zero : IsUniformlySmoothBounded (0 : AdelicOddUnitary E n → ℂ) := fun N => ⟨0, fun g s x => by simp⟩
theorem sobolev_bound_testFunction (h : LocallyIntegrableOnGroup μ v) (hB : ∀ β, UnitaryCuspidalDecay.IsGen (S := OddFormMatrix n (AdeleRingProduct E)) β → ∃ C, ∀ x, ‖cv μ β v x‖ ≤ C) {α : AdelicOddUnitary E n → ℂ}
    (hα : α ∈ UnitaryTestFunctions (OddFormMatrix n (AdeleRingProduct E))) : IsUniformlySmoothBounded (cv μ α v) := by
  obtain ⟨d, p, c, sd⟩ := span_data (E := E) (n := n)
  induction hα using Submodule.span_induction with
  | mem α hα => exact fun N => smoothBounded_gen h hB sd N α hα
  | zero =>
    have : cv μ (0 : AdelicOddUnitary E n → ℂ) v = 0 := funext fun x => by simp [cv]
    rw [this]; exact IsUniformlySmoothBounded.zero
  | add α β ha hb ia ib =>
    have : cv μ (α + β) v = cv μ α v + cv μ β v := funext fun x => by
      simp only [cv, Pi.add_apply, add_mul]
      exact integral_add (h.int (SmoothedVectors.test_cs ha).1 (SmoothedVectors.test_cs ha).2 x) (h.int (SmoothedVectors.test_cs hb).1 (SmoothedVectors.test_cs hb).2 x)
    rw [this]; exact ia.add ib
  | smul w α ha ia =>
    have : cv μ (w • α) v = w • cv μ α v := funext fun x => by
      simp only [cv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [this]; exact ia.smul w
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding LocalHarmonicAnalysis.CuspFormDecay
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG matL mL pF pI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] UnitaryWhittaker.SmoothedVectors.linearOrderIndexG
theorem update_zero_mul (w : Pl E) (d : Fv E w) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AutomorphicRepresentationsGL.upd w 0 d * x = AutomorphicRepresentationsGL.upd w 0 (d * AutomorphicRepresentationsGL.ev w x) := by
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  by_cases h : v = w
  · subst h; simp [AutomorphicRepresentationsGL.ev_update_self]
  · simp [AutomorphicRepresentationsGL.ev_update_ne h]
theorem update_mem_integralAdeles₂ (w : Pl E) {d : Fv E w} (h : ‖d‖ ≤ 1) : AutomorphicRepresentationsGL.upd w 0 d ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := fun v => by
  by_cases e : v = w
  · subst e; simpa [AutomorphicRepresentationsGL.ev_update_self] using h
  · simp [AutomorphicRepresentationsGL.ev_update_ne e]
theorem loc_of (ψ : UnramifiedTraceCharacter E) {x : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (h : ∀ d ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E, ψ.χ (0, d * x) = 1) (w : Pl E) {d : Fv E w} (hd : ‖d‖ ≤ 1) :
    ψ.loc w (d * AutomorphicRepresentationsGL.ev w x) = 1 := by
  have := h _ (update_mem_integralAdeles₂ w hd)
  rw [update_zero_mul, ψ.loc_eq] at this
  exact Circle.ext (by rw [this]; simp)
theorem loc_ne (ψ : UnramifiedTraceCharacter E) (w : Pl E) : ∃ x, ψ.loc w x ≠ 1 := by
  by_contra! k
  have h0 : (0, AutomorphicRepresentationsGL.upd w 0 (1 : Fv E w)) = (0 : AdeleRingProduct E) := ψ.ps.nd _ fun y => by
    have e : y * (0, AutomorphicRepresentationsGL.upd w 0 (1 : Fv E w)) = (0, AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y.2)) := by
      refine Prod.ext (by simp) ?_
      show y.2 * AutomorphicRepresentationsGL.upd w 0 1 = _
      rw [mul_comm, update_zero_mul, one_mul]
    rw [e, ψ.loc_eq, k]; simp
  have := congrArg (fun z : AdeleRingProduct E => AutomorphicRepresentationsGL.ev w z.2) h0
  simp [AutomorphicRepresentationsGL.ev_update_self] at this
theorem cond (ψ : UnramifiedTraceCharacter E) : ∃ M : ℕ, 0 < M ∧ ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ E, (∀ d ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E, ψ.χ (0, d * x) = 1) → (M : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  classical
  choose x1 hx1 using loc_ne ψ
  have hT : {w | ¬ Unram w (ψ.loc w)}.Finite := ψ.unram
  set T := hT.toFinset with hTd
  choose N N0 hN using fun w => RankinSelbergTheory.den_one (AutomorphicRepresentationsGL.upd w 0 (x1 w))
  refine ⟨∏ w ∈ T, N w, Finset.prod_pos fun w _ => N0 w, fun x hx w => ?_⟩
  have hM1 : ‖AutomorphicRepresentationsGL.ev w (((∏ w ∈ T, N w : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ E))‖ ≤ 1 := (natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) _) w
  rw [map_mul, norm_mul]
  by_cases hw : w ∈ T
  · have hlt : ‖AutomorphicRepresentationsGL.ev w x‖ < ‖x1 w‖ := by
      by_contra! k
      have x0 : x1 w ≠ 0 := fun e => hx1 w (by rw [e]; exact AddChar.map_zero_eq_one _)
      have xw : AutomorphicRepresentationsGL.ev w x ≠ 0 := fun e => x0 (norm_eq_zero.1 (le_antisymm (by simpa [e] using k) (norm_nonneg _)))
      have := loc_of ψ hx w (d := x1 w / AutomorphicRepresentationsGL.ev w x) (by
        rw [norm_div]; exact div_le_one_of_le₀ k (norm_nonneg _))
      rw [div_mul_cancel₀ _ xw] at this
      exact hx1 w this
    have e : ‖AutomorphicRepresentationsGL.ev w ((N w : AutomorphicRepresentationsGL.FiniteAdeles₄ E))‖ * ‖x1 w‖ ≤ 1 := by
      have := hN w w
      rwa [map_mul, AutomorphicRepresentationsGL.ev_update_self, norm_mul] at this
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (∏ w ∈ T, N w : ℕ) = N w * r := Finset.dvd_prod_of_mem _ hw
    have hr1 : ‖AutomorphicRepresentationsGL.ev w ((r : AutomorphicRepresentationsGL.FiniteAdeles₄ E))‖ ≤ 1 := (natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) _) w
    rw [hr, Nat.cast_mul, map_mul, norm_mul]
    calc _ ≤ (‖AutomorphicRepresentationsGL.ev w (N w : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖ * ‖AutomorphicRepresentationsGL.ev w (r : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) * ‖x1 w‖ :=
          mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = ‖AutomorphicRepresentationsGL.ev w (r : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖ * (‖AutomorphicRepresentationsGL.ev w (N w : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖ * ‖x1 w‖) := by ring
      _ ≤ 1 * 1 := mul_le_mul hr1 e (by positivity) zero_le_one
      _ = 1 := one_mul _
  · have hu : Unram w (ψ.loc w) := by
      by_contra k
      exact hw (hT.mem_toFinset.2 k)
    obtain ⟨x0, h1, h2⟩ := hu.2
    have : ‖AutomorphicRepresentationsGL.ev w x‖ ≤ 1 := by
      by_contra! k
      have q := (one_lt_norm_iff (v := w) _).1 k
      have xw : AutomorphicRepresentationsGL.ev w x ≠ 0 := fun e => by simp [e] at k; linarith
      have := loc_of ψ hx w (d := x0 / AutomorphicRepresentationsGL.ev w x) (by
        rw [norm_div]; exact div_le_one_of_le₀ (h1.trans q) (norm_nonneg _))
      rw [div_mul_cancel₀ _ xw] at this
      exact h2 this
    exact mul_le_one₀ hM1 (norm_nonneg _) this
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding LocalHarmonicAnalysis.CuspFormDecay
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG matL mL pF pI eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {χ : AddChar (AdeleRingProduct E) ℂ}
attribute [local instance] UnitaryWhittaker.SmoothedVectors.linearOrderIndexG
open Classical in
def ComplexPlaceAdele (w : AutomorphicRepresentationsGL.CP E) (x : ℂ) : AdeleRingProduct E := ((0, Pi.single w x), 0)
theorem nsmul_Xw (w : AutomorphicRepresentationsGL.CP E) (k : ℕ) (x : ℂ) : k • ComplexPlaceAdele w x = ComplexPlaceAdele w (k • x) := by
  classical
  refine Prod.ext (Prod.ext (by simp [ComplexPlaceAdele]) (funext fun v => ?_)) (by simp [ComplexPlaceAdele])
  by_cases h : v = w
  · subst h; simp [ComplexPlaceAdele]
  · simp [ComplexPlaceAdele, h]
theorem mul_complexPlaceAdele (y : AdeleRingProduct E) (w : AutomorphicRepresentationsGL.CP E) (x : ℂ) : y * ComplexPlaceAdele w x = ComplexPlaceAdele w (y.1.2 w * x) := by
  classical
  refine Prod.ext (Prod.ext (by simp [ComplexPlaceAdele]) (funext fun v => ?_)) (by simp [ComplexPlaceAdele])
  by_cases h : v = w
  · subst h; simp [ComplexPlaceAdele]
  · simp [ComplexPlaceAdele, h]
theorem arch_xi (h : IsNondegenerateAdeleCharacter χ) (w : AutomorphicRepresentationsGL.CP E) : ∃ ξ : ℂ, 1 ≤ ‖χ (ComplexPlaceAdele w ξ) - 1‖ := by
  classical
  by_contra! k
  have t : ∀ x, χ (ComplexPlaceAdele w x) = 1 := fun x => AdelicSymplecticBasics.no_small (h.nrm _) fun j => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_Xw]; exact k _
  have := h.nd (ComplexPlaceAdele w 1) fun y => by rw [mul_complexPlaceAdele]; exact t _
  have := congrFun (congrArg (fun z : AdeleRingProduct E => z.1.2) this) w
  simp [ComplexPlaceAdele] at this
theorem chr (h : IsNondegenerateAdeleCharacter χ) : ∃ c : ℝ, 0 < c ∧ ∀ z : AdelicVector₂ E n, RankinSelbergTheory.inf z ≠ 0 → ∃ s : Sv E n, ‖s‖ * ‖RankinSelbergTheory.inf z‖ ≤ c ∧
    1 ≤ ‖χ (∑ j, iv s j * z j) - 1‖ := by
  classical
  choose ξ hξ using arch_xi (E := E) h
  refine ⟨1 + ∑ w, ‖ξ w‖, by positivity, fun z hz => ?_⟩
  set R := ‖RankinSelbergTheory.inf z‖ with hR
  have R0 : 0 < R := norm_pos_iff.2 hz
  obtain ⟨j, w, hjw⟩ : ∃ j w, R ≤ ‖(z j).1.2 w‖ := by
    by_contra! k
    refine lt_irrefl R ((pi_norm_lt_iff R0).2 fun j => ?_)
    show ‖(z j).1‖ < R
    rw [Prod.norm_def]
    refine max_lt (by rw [show (z j).1.1 = 0 from funext fun w => isEmptyElim w, norm_zero]; exact R0)
      ((pi_norm_lt_iff R0).2 fun w => k j w)
  set ζ := (z j).1.2 w with hζ
  have ζ0 : ζ ≠ 0 := fun e => by simp [e] at hjw; linarith
  refine ⟨Pi.single j ((0, Pi.single w (ξ w / ζ)) : ArchimedeanCompletionProduct E), ?_, ?_⟩
  · have n1 : ‖(Pi.single j ((0, Pi.single w (ξ w / ζ)) : ArchimedeanCompletionProduct E) : Sv E n)‖ ≤ ‖ξ w / ζ‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      by_cases e : i = j
      · subst e
        rw [Pi.single_eq_same, Prod.norm_def]
        refine max_le (by simp; positivity) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun v => ?_)
        by_cases e' : v = w
        · subst e'; simp
        · simp [e']; positivity
      · simp [e]; positivity
    calc _ ≤ ‖ξ w / ζ‖ * ‖ζ‖ := mul_le_mul n1 hjw R0.le (norm_nonneg _)
      _ = ‖ξ w‖ := by rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 ζ0)]
      _ ≤ ∑ w, ‖ξ w‖ := Finset.single_le_sum (f := fun w => ‖ξ w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
      _ ≤ _ := by linarith
  · have e : ∑ i, iv (Pi.single j ((0, Pi.single w (ξ w / ζ)) : ArchimedeanCompletionProduct E) : Sv E n) i * z i = ComplexPlaceAdele w (ξ w) := by
      rw [Finset.sum_eq_single j (fun i _ hi => by
        have : iv (Pi.single j ((0, Pi.single w (ξ w / ζ)) : ArchimedeanCompletionProduct E) : Sv E n) i = 0 := by simp [iv, hi]
        rw [this, zero_mul]) (by simp)]
      have : iv (Pi.single j ((0, Pi.single w (ξ w / ζ)) : ArchimedeanCompletionProduct E) : Sv E n) j = ComplexPlaceAdele w (ξ w / ζ) := by simp [iv, ComplexPlaceAdele]
      rw [this, mul_comm, mul_complexPlaceAdele, ← hζ, mul_div_cancel₀ _ ζ0]
    rw [e]; exact hξ w
theorem ch_vecMul_eq_sum_ya (χ : AddChar (AdeleRingProduct E) ℂ) (y : Fin n → E) (s : AdelicVector₂ E n) (a : LA E n) :
    ch χ y (s ᵥ* (jG a).valᴴ) = χ (∑ j, s j * ya y a j) := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch]
  congr 1
  simp only [vecMul, dotProduct, conjTranspose_apply, ya, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
theorem norm_nilpotentMatrix_le (s : Sv E n) : ‖UnipotentTangentMatrix s‖ ≤ ‖s‖ := by
  have h0 := norm_nonneg s
  refine (pi_norm_le_iff_of_nonneg h0).2 fun a => (pi_norm_le_iff_of_nonneg h0).2 fun b => ?_
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;> simp [UnipotentTangentMatrix, h0]
  · exact norm_le_pi_norm s i
  · exact norm_le_pi_norm s j
theorem norm_Yv_le_of_isCompact {C : Set (AdelicOddUnitary E n)} (hC : IsCompact C) : ∃ c : ℝ, 0 ≤ c ∧ ∀ g ∈ C, ∀ s, ‖ConjugatedNilpotentDirection g s‖ ≤ c * ‖s‖ := by
  have c1 : Continuous fun g : AdelicOddUnitary E n => ‖matL g⁻¹.1‖ * ‖matL g.1‖ :=
    ((UnitaryCuspidalDecay.continuous_archimedeanMatrix (S := OddFormMatrix n (AdeleRingProduct E))).comp continuous_inv).norm.mul (UnitaryCuspidalDecay.continuous_archimedeanMatrix (S := OddFormMatrix n (AdeleRingProduct E))).norm
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn c1.continuousOn
  set k : ℝ := ((Fintype.card (OddUnitaryIndex n) : ℕ) : ℝ) with hk
  refine ⟨k * k * |B|, by positivity, fun g hg s => ?_⟩
  have b := (hB g hg)
  rw [Real.norm_of_nonneg (by positivity)] at b
  have s1 := LocalHarmonicAnalysis.FlathNumberField.norm_matrixMul_le₂ (mL (matL g⁻¹.1) (UnipotentTangentMatrix s)) (matL g.1)
  have s2 := LocalHarmonicAnalysis.FlathNumberField.norm_matrixMul_le₂ (matL g⁻¹.1) (UnipotentTangentMatrix s)
  have s3 := norm_nilpotentMatrix_le s
  calc ‖ConjugatedNilpotentDirection g s‖ ≤ k * (‖mL (matL g⁻¹.1) (UnipotentTangentMatrix s)‖ * ‖matL g.1‖) := s1
    _ ≤ k * ((k * (‖matL g⁻¹.1‖ * ‖s‖)) * ‖matL g.1‖) := by gcongr; exact s2.trans (by gcongr)
    _ = k * k * (‖matL g⁻¹.1‖ * ‖matL g.1‖) * ‖s‖ := by ring
    _ ≤ _ := by gcongr; exact b.trans (le_abs_self _)
def fv (δ : Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AdelicVector₂ E n := fun i => (0, δ i)
theorem continuous_finiteVectorInclusion : Continuous (fv : (Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E) → AdelicVector₂ E n) := continuous_pi fun i =>
  continuous_const.prodMk (continuous_apply i)
theorem finiteVectorInclusion_zero : fv (0 : Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E) = 0 := funext fun i => rfl
theorem pC_uX_fv_eq_one (w : AutomorphicRepresentationsGL.CP E) (δ : Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E) : archimedeanProjection w (uX (fv δ) : AdelicOddUnitary E n) = 1 := by
  refine Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))
  show eC w ((UnitaryLift.mat (uG (fv δ) (bX (fv δ)) (bX_add_conjTranspose _)) a b : AdeleRingProduct E)) = (1 : Matrix _ _ ℂ) a b
  rw [mat_heisenbergElement]
  have e0 : ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ E, eC w ((0, x) : AdeleRingProduct E) = 0 := fun x => rfl
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;>
    simp [bX, fv, vecMulVec_apply, one_apply, apply_ite (eC w), e0, eC_map_star]
theorem lev_tube {φ : AdelicOddUnitary E n → ℂ} (hφ : IsFiniteSmooth φ) {C : Set (AdelicOddUnitary E n)} (hC : IsCompact C) : ∃ M : ℕ, 0 < M ∧
    ∀ j, ∀ d ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E, ∀ g ∈ C, rt (g⁻¹ * uX (fv (Pi.single j ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * d))) * g) φ = φ := by
  classical
  obtain ⟨O, hO, hU⟩ := isOpen_induced_iff.1 hφ
  have h1 : (1 : AdelicOddUnitary E n) ∈ O := by
    have : (1 : FiniteAdelicSubgroup E n) ∈ Subtype.val ⁻¹' O := by
      rw [hU]; exact funext fun g => congrArg φ (mul_one g)
    exact this
  have fc : Continuous fun p : (Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E) × AdelicOddUnitary E n => p.2⁻¹ * uX (fv p.1) * p.2 :=
    (continuous_snd.inv.mul (continuous_uX.comp (continuous_finiteVectorInclusion.comp continuous_fst))).mul continuous_snd
  have ev : ∀ᶠ δ in 𝓝 (0 : Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E), ∀ g ∈ C, g⁻¹ * uX (fv δ) * g ∈ O :=
    hC.eventually_forall_of_forall_eventually fun g _ => by
      refine fc.continuousAt.eventually (hO.mem_nhds ?_)
      simpa [finiteVectorInclusion_zero, heisenbergSection_zero] using h1
  have hV : ⋂ j, (fun d : AutomorphicRepresentationsGL.FiniteAdeles₄ E => (Pi.single j d : Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E)) ⁻¹' {δ | ∀ g ∈ C, g⁻¹ * uX (fv δ) * g ∈ O} ∈ 𝓝 (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
    iInter_mem.2 fun j => by
      have cs : Continuous fun d : AutomorphicRepresentationsGL.FiniteAdeles₄ E => (Pi.single j d : Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ E) := continuous_pi fun i => by
        by_cases e : i = j
        · subst e
          simp only [Pi.single_eq_same]
          exact continuous_id
        · simpa [Pi.single_eq_of_ne e] using continuous_const
      refine cs.continuousAt.preimage_mem_nhds ?_
      rw [Pi.single_zero]
      exact ev
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small hV
  refine ⟨M, M0, fun j d hd g hg => ?_⟩
  have m := Set.mem_iInter.1 (hM d hd) j g hg
  have hf : g⁻¹ * uX (fv (Pi.single j ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * d))) * g ∈ FiniteAdelicSubgroup E n :=
    Subgroup.mem_iInf.2 fun w => MonoidHom.mem_ker.2 (by simp [pC_uX_fv_eq_one])
  have : (⟨_, hf⟩ : FiniteAdelicSubgroup E n) ∈ Subtype.val ⁻¹' O := m
  rw [hU] at this
  exact this
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding LocalHarmonicAnalysis.CuspFormDecay
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG matL mL pF pI eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {FX : Set (Fin n → AdeleRingProduct E)} {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
attribute [local instance] UnitaryWhittaker.SmoothedVectors.linearOrderIndexG
theorem sum_finiteVectorInclusion_single_mul (j : Fin n) (t : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (z : AdelicVector₂ E n) : ∑ i, fv (Pi.single j t) i * z i = (0, t * (z j).2) := by
  classical
  rw [Finset.sum_eq_single j (fun i _ hi => by
    have : fv (Pi.single j t) i = 0 := by simp [fv, hi]
    rw [this, zero_mul]) (by simp)]
  exact Prod.ext (by simp [fv]) (by simp [fv])
theorem lev_part (ψ : UnramifiedTraceCharacter E) (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU)
    (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (hG : ΓG E n = ΓU _) {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) (hf : IsFiniteSmooth φ)
    {C : Set (AdelicOddUnitary E n)} (hC : IsCompact C) : ∃ L : ℕ, 0 < L ∧ ∀ (y : Fin n → E) (a : LA E n), ∀ g ∈ C,
      cfX ψ.χ FX (unipotentAverage νU FU φ) y (emb (mH (jG a)) * g) ≠ 0 → RankinSelbergTheory.Lev L (ya y a) := by
  obtain ⟨M0, p0, hM0⟩ := lev_tube hf hC
  obtain ⟨M1, p1, hM1⟩ := cond ψ
  refine ⟨M1 * M0, Nat.mul_pos p1 p0, fun y a g hg hc j => ?_⟩
  set z := ya y a with hz
  have key : ∀ d ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E, ψ.χ (0, d * ((M0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (z j).2)) = 1 := fun d hd => by
    have e := cfX_unipotentAverage_rt q ψ.ps hF hG h.inv (fv (Pi.single j ((M0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * d))) (jG a) g y
    rw [hM0 j d hd g hg] at e
    have c1 : ch ψ.χ y (fv (Pi.single j ((M0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * d)) ᵥ* (jG a).valᴴ) = 1 :=
      (mul_right_cancel₀ hc ((one_mul _).trans e)).symm
    rw [ch_vecMul_eq_sum_ya, sum_finiteVectorInclusion_single_mul, ← hz] at c1
    rw [← c1]
    congr 2
    ring
  have := hM1 _ key
  rw [Nat.cast_mul, mul_assoc]
  exact this
theorem bd_part (ψ : UnramifiedTraceCharacter E) (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU)
    (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) (hG : ΓG E n = ΓU _)
    {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) (hS : IsUniformlySmoothBounded φ) {C : Set (AdelicOddUnitary E n)} (hC : IsCompact C) (N : ℝ) :
    ∃ B : ℝ, ∀ (y : Fin n → E) (a : LA E n), ∀ g ∈ C,
      ‖cfX ψ.χ FX (unipotentAverage νU FU φ) y (emb (mH (jG a)) * g)‖ ≤ B * (1 + ‖RankinSelbergTheory.inf (ya y a)‖) ^ (-N) := by
  obtain ⟨c, c0, hc⟩ := chr (n := n) ψ.ps
  obtain ⟨cY, cY0, hY⟩ := norm_Yv_le_of_isCompact hC
  set M := ⌈max N 0⌉₊ with hMd
  have NM : N ≤ M := (le_max_left _ _).trans (Nat.le_ceil _)
  obtain ⟨C0, hC0⟩ := h.bd
  obtain ⟨CM, hCM⟩ := hS M
  refine ⟨2 ^ M * (|C0| + |CM| * (cY * c) ^ M), fun y a g hg => ?_⟩
  set z := ya y a with hz
  set R := ‖RankinSelbergTheory.inf z‖ with hR
  set cc := cfX ψ.χ FX (unipotentAverage νU FU φ) y (emb (mH (jG a)) * g) with hcc
  have R0 : 0 ≤ R := norm_nonneg _
  have p1 : (1 + R) ^ (-(M : ℝ)) ≤ (1 + R) ^ (-N) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have p2 : (1 + R) ^ (-(M : ℝ)) = ((1 + R) ^ M)⁻¹ := by rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
  have pp : 0 < (1 + R) ^ M := by positivity
  have B0 : 0 ≤ 2 ^ M * (|C0| + |CM| * (cY * c) ^ M) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p1 B0)
  rw [p2, ← div_eq_mul_inv, le_div_iff₀ pp]
  have b0 : ‖cc‖ ≤ |C0| := (norm_cfX_le ψ.ps h1 (norm_unipotentAverage_le q hC0) y _).trans (le_abs_self _)
  by_cases hR1 : R ≤ 1
  · have : (1 + R) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
    calc ‖cc‖ * (1 + R) ^ M ≤ |C0| * 2 ^ M := mul_le_mul b0 this pp.le (abs_nonneg _)
      _ ≤ _ := by
        have : 0 ≤ |CM| * (cY * c) ^ M := by positivity
        nlinarith [pow_pos (two_pos (α := ℝ)) M]
  · push_neg at hR1
    have hz0 : RankinSelbergTheory.inf z ≠ 0 := fun e => by rw [hR, e, norm_zero] at hR1; linarith
    obtain ⟨s, s1, s2⟩ := hc z hz0
    have it := cfX_differenceOperator_pow q ψ.ps hF h1 hG h (iv s) (jG a) g y M
    have e1 : g⁻¹ * uX (iv s) * g = eY g s 1 := by simp [eY]
    rw [e1, ch_vecMul_eq_sum_ya, ← hz, ← hcc] at it
    have b1 : ‖cfX ψ.χ FX (unipotentAverage νU FU ((DifferenceOperator (eY g s 1) ^ M) φ)) y (emb (mH (jG a)) * g)‖ ≤ CM * ‖ConjugatedNilpotentDirection g s‖ ^ M :=
      norm_cfX_le ψ.ps h1 (norm_unipotentAverage_le q (hCM g s)) y _
    rw [it, norm_mul, norm_pow] at b1
    have b2 : ‖cc‖ ≤ ‖ψ.χ (∑ j, iv s j * z j) - 1‖ ^ M * ‖cc‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ s2)
    have b3 : ‖cc‖ ≤ |CM| * (cY * ‖s‖) ^ M := (b2.trans b1).trans (by
      refine mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) (hY g hg s) M) (by positivity) (abs_nonneg _))
    have b4 : (1 + R) ^ M ≤ 2 ^ M * R ^ M := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) M
    have b5 : (cY * ‖s‖) ^ M * R ^ M ≤ (cY * c) ^ M := by
      rw [← mul_pow, mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left s1 cY0) M
    calc ‖cc‖ * (1 + R) ^ M ≤ (|CM| * (cY * ‖s‖) ^ M) * (2 ^ M * R ^ M) :=
          mul_le_mul b3 b4 pp.le (by positivity)
      _ = 2 ^ M * (|CM| * ((cY * ‖s‖) ^ M * R ^ M)) := by ring
      _ ≤ 2 ^ M * (|CM| * (cY * c) ^ M) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (abs_nonneg _)
end UnitaryWhittaker.Four
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.Four
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding LocalHarmonicAnalysis.CuspFormDecay
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG matL mL pF pI eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
attribute [local instance] UnitaryWhittaker.SmoothedVectors.linearOrderIndexG
theorem isUniformlySmoothBounded_of_smoothVector (base : Base) (hU : Unr E) (hpl : PlaceDecomposition ψ n) (hs : SmoothedVectorProperties ψ m) (hs2 : SmoothedVectorOfApproximation m) {σ : Rep E n} (hσ : IsCusp m σ)
    {φ : AdelicOddUnitary E n → ℂ} (hφ : SmV m σ φ) : IsUniformlySmoothBounded φ := by
  have := m.haar
  obtain ⟨-, -, hHt, hMe, -, -⟩ := base
  have hM := hMe E (OddUnitaryIndex n) _ (unitaryDatumG E n) hU
  have hH := hHt E (OddUnitaryIndex n)
  have hG : ΓG E n = ΓU _ := hpl.2.2.2.2.2.2.2.2.2.2.1
  have hR := (hM.2.2.2.1 m.μ m.haar).1
  have hD : IsFundamentalDomain (ΓU (OddFormMatrix n (AdeleRingProduct E))) m.D m.μ := hG ▸ m.fd
  have h2 := hφ.2
  clear hφ
  induction h2 using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨α, hα, v, vm, vi, va, rfl⟩ := hf
    have cl : SmoothedVectors.Cl (ΓG E n) m.μ m.D σ v := ⟨vm, vi, va⟩
    have ml := cl.memLp hσ.1
    have hv : LocallyIntegrableOnGroup m.μ v := ⟨vm, fun K hK x => by
      obtain ⟨w, wc, w0, hw⟩ := SmoothedVectors.exists_continuous_latticeCountLocalBound (unitaryDatumG E n) hH hM hD hK
      refine ne_top_of_le_ne_top ?_ (hw v vm (fun γ hγ g => vi γ (hG ▸ hγ) g) x)
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ml.eLpNorm_ne_top⟩
    refine sobolev_bound_testFunction hv (fun β hβ => ?_) hα
    have := hs2 σ hσ β (Submodule.subset_span hβ) v vm vi va
    exact ((hs σ hσ).1 _ _ 0 1 this this).2.2.2.2.1
  | zero => exact IsUniformlySmoothBounded.zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.smul c
theorem borelDatum_parabolicWeight_neg {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) (i : ι) : u.maximalParabolicCocharacter₂ u.n (u.τ i) = -u.maximalParabolicCocharacter₂ u.n i := by
  simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂, u.neg, sub_self]
  split_ifs <;> omega
theorem borelDatum_parabolicWeight_mono {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) (i j : ι) (h : u.wt i ≤ u.wt j) : u.maximalParabolicCocharacter₂ u.n i ≤ u.maximalParabolicCocharacter₂ u.n j := by
  simp only [UnitaryBorelDatum.maximalParabolicCocharacter₂, sub_self]
  split_ifs <;> omega
theorem ya_one_eq_rv (y : Fin n → E) : ya y (1 : LA E n) = RankinSelbergTheory.rv y := funext fun j => by
  simp [ya, RankinSelbergTheory.rv, one_apply, apply_ite star]
theorem main (base : Base) (hU : Unr E) (hn : 1 ≤ n) (hpl : PlaceDecomposition ψ n) (hs : SmoothedVectorProperties ψ m) (hs2 : SmoothedVectorOfApproximation m) : StFour ψ m := by
  intro σ φ hσ hφ νU FU q FX hF h1
  have hG : ΓG E n = ΓU _ := hpl.2.2.2.2.2.2.2.2.2.2.1
  have hc := hσ.1.1 hφ.1
  have hp := ((hs σ hσ).1 φ φ 0 1 hφ hφ).2.2.2
  have hB : Bc φ := ⟨hc.1, hp.2.1, hc.2.1⟩
  have hS := isUniformlySmoothBounded_of_smoothVector base hU hpl hs hs2 hσ hφ
  obtain ⟨hI, -, -, hMe, -, -⟩ := id base
  have hM := hMe E (OddUnitaryIndex n) _ (unitaryDatumG E n) hU
  refine ⟨fun g => ?_, fun g => ?_, ?_⟩
  · obtain ⟨L, L0, hL⟩ := lev_part ψ q hF hG hB hp.1 (isCompact_singleton (x := g))
    obtain ⟨B, hBd⟩ := bd_part ψ q hF h1 hG hB hS (isCompact_singleton (x := g)) (RankinSelbergTheory.nd E (Fin n) + 1)
    have e1 : emb (mH (jG (1 : LA E n))) * g = g := by simp
    have sm := (RankinSelbergTheory.wt_sum (K := E) (ι := Fin n) L0 (lt_add_one (RankinSelbergTheory.nd E (Fin n)))).mul_left B
    have hsum : Summable fun y => ‖cf ψ.χ FX (fun t => unipotentAverage νU FU φ (UnitaryLift.uX t * g)) y‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_) sm
      have b := hBd y 1 g rfl
      have l := hL y 1 g rfl
      rw [e1, ya_one_eq_rv] at b l
      unfold RankinSelbergTheory.wt
      split_ifs with hl
      · exact b
      · have : cfX ψ.χ FX (unipotentAverage νU FU φ) y g = 0 := by_contra fun k => hl (l k)
        rw [mul_zero]
        exact (norm_eq_zero.2 this).le
    have fb := let ⟨C, hC⟩ := hB.bd; (⟨C, fun t => norm_unipotentAverage_le q hC _⟩ : ∃ C, ∀ t, ‖unipotentAverage νU FU φ (UnitaryLift.uX t * g)‖ ≤ C)
    have := hasSum_cf_apply_zero (f := fun t => unipotentAverage νU FU φ (UnitaryLift.uX t * g)) ψ.ps hF h1
      ((continuous_unipotentAverage q hB).comp (continuous_uX.mul continuous_const)) fb (isRationallyPeriodic_unipotentAverage q hG hB.inv g) hsum
    simp only [heisenbergSection_zero, one_mul] at this
    exact this
  · have e : (unitaryDatumG E n).maximalParabolicCocharacter₂ n = wG (maximalParabolicWeight n n) := unitaryDatumG_wQ n n le_rfl
    obtain ⟨ν, D, qD⟩ := (hM.2.2.2.2 (wG (maximalParabolicWeight n n)) (fun i => by rw [← e]; exact borelDatum_parabolicWeight_neg (unitaryDatumG E n) i)
      (fun i j h => by rw [← e]; exact borelDatum_parabolicWeight_mono (unitaryDatumG E n) i j h)).1
    have qD' : IsQ (ΓG E n) (UQ n n (AdeleRingProduct E)) ν D := hG ▸ qD
    exact c_zero q ψ.ps hF h1 hG hB qD' (fun g => hc.2.2.2 _ ⟨n, hn, le_rfl, rfl⟩ ν D qD' g) g
  · have hK : IsCompact (emb '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) : Set (AdelicOddUnitary E n)) :=
      ((hI E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU).1).image emb_cont
    obtain ⟨L, L0, hL⟩ := lev_part ψ q hF hG hB hp.1 hK
    refine ⟨L, L0, fun N => ?_⟩
    obtain ⟨B, hBd⟩ := bd_part ψ q hF h1 hG hB hS hK N
    refine ⟨B, fun y a k hk => ?_⟩
    have e : (emb (UnitaryWhittaker.mA a * k) : AdelicOddUnitary E n) = emb (mH (jG a)) * emb k := by rw [map_mul]; rfl
    rw [e]
    exact ⟨hBd y a _ ⟨k, hk, rfl⟩, hL y a _ ⟨k, hk, rfl⟩⟩
end UnitaryWhittaker.Four
namespace UnitaryWhittaker.UnitaryUnfolding
theorem tFour : UnipotentFourierExpansionAll := fun base E _ _ _ n ψ m hU hn hpl hs hs2 => Four.main base hU hn hpl hs hs2
end UnitaryWhittaker.UnitaryUnfolding
end
end
