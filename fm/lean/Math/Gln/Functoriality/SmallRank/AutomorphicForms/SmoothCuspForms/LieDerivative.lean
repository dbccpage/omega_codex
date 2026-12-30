import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
open NumberField Matrix MeasureTheory Filter Topology Set NormedSpace
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open AutomorphicRepresentationsGL RankinSelbergTheory.A1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ}
def eX (X : ArchimedeanMatrixAlgebra₂ K n) (t : ℝ) : ArchimedeanGL₃ K n := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).ex ⟨X, Submodule.mem_top⟩ t
theorem rI_eX_eq_exp_smul (X : ArchimedeanMatrixAlgebra₂ K n) (t : ℝ) : rI (eX X t) = exp (t • X) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).r_ex _ t
theorem eX_zero (X : ArchimedeanMatrixAlgebra₂ K n) : eX X 0 = 1 := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).ex_zero _
def dX (X : ArchimedeanMatrixAlgebra₂ K n) (φ : G K n → ℂ) (g : G K n) : ℂ := fderiv ℝ (lc φ g) 1 X
theorem one_le_inf : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
theorem lc_mul (φ : G K n → ℂ) (g : G K n) (h : ArchimedeanGL₃ K n) {N} (hN : N ∈ range rI) :
    lc φ (g * (h, 1)) N = lc φ g (rI h * N) := by
  obtain ⟨y, rfl⟩ := hN
  rw [← map_mul, localChart_matrixRealisation, localChart_matrixRealisation]; congr 1; ext <;> simp [mul_assoc]
theorem lieDerivative_mul_arch (hs : Sm φ) (X : ArchimedeanMatrixAlgebra₂ K n) (g : G K n) (h : ArchimedeanGL₃ K n) :
    dX X φ (g * (h, 1)) = fderiv ℝ (lc φ g) (rI h) (rI h * X) := by
  have e : lc φ (g * (h, 1)) =ᶠ[𝓝 1] fun N => lc φ g (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h) N) :=
    mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun N hN => lc_mul φ g h hN
  have d := (Sm.at hs g h).differentiableAt one_le_inf
  rw [show rI h = ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h) 1 by simp] at d
  have hd := (HasFDerivAt.comp (1 : ArchimedeanMatrixAlgebra₂ K n) d.hasFDerivAt
    (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h)).hasFDerivAt).congr_of_eventuallyEq e
  unfold dX
  refine (congrArg (fun L : ArchimedeanMatrixAlgebra₂ K n →L[ℝ] ℂ => L X) hd.fderiv).trans ?_
  simp only [ContinuousLinearMap.mul_apply', mul_one]; rfl
theorem hasDerivAt_lieDerivative (hs : Sm φ) (X : ArchimedeanMatrixAlgebra₂ K n) (g : G K n) (t : ℝ) :
    HasDerivAt (fun s => φ (g * (eX X s, 1))) (dX X φ (g * (eX X t, 1))) t := by
  rw [lieDerivative_mul_arch hs, rI_eX_eq_exp_smul]
  have d := ((Sm.at hs g (eX X t)).differentiableAt one_le_inf).hasFDerivAt
  rw [rI_eX_eq_exp_smul] at d
  refine (d.comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  show φ (g * (eX X s, 1)) = lc φ g (exp (s • X))
  rw [← rI_eX_eq_exp_smul, localChart_matrixRealisation]
theorem norm_dX_le {B : ℝ} (h : RightDerivativesBounded₂ 1 B φ) (X : ArchimedeanMatrixAlgebra₂ K n) (g : G K n) : ‖dX X φ g‖ ≤ B * ‖X‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := h 1 le_rfl g
  rwa [norm_iteratedFDeriv_one] at this
theorem lc_fix {U : Subgroup (GF K n)} (hf : Fix U φ) {u} (hu : u ∈ U) (g : G K n) : lc φ (g * (1, u)) = lc φ g := by
  funext M; simp only [lc]; rw [← hf u hu (g * (uI M, 1))]; congr 1; ext <;> simp [mul_assoc]
theorem fix_dX {U : Subgroup (GF K n)} (hf : Fix U φ) (X : ArchimedeanMatrixAlgebra₂ K n) : Fix U (dX X φ) := fun u hu g => by
  simp only [dX, lc_fix hf hu g]
theorem continuous_dX (hs : Sm φ) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (hf : Fix U φ) (X : ArchimedeanMatrixAlgebra₂ K n) :
    Continuous (dX X φ) := continuous_iff_continuousAt.2 fun g0 => by
  let Ψ : ArchimedeanGL₃ K n → ℂ := fun h => fderiv ℝ (lc φ g0) (rI h) (rI h * X)
  have cf : ContinuousOn (fun M => fderiv ℝ (lc φ g0) M) (range rI) :=
    (hs g0).continuousOn_fderiv_of_isOpen isOpen_range_rI (by simp)
  have cΨ : Continuous Ψ := (cf.comp_continuous isEmbedding_rI.continuous fun h => ⟨h, rfl⟩).clm_apply
    (isEmbedding_rI.continuous.mul continuous_const)
  have cp : Continuous fun g : G K n => (g0⁻¹ * g) := continuous_const.mul continuous_id
  refine ((cΨ.comp (continuous_fst.comp cp)).continuousAt).congr ?_
  have o : IsOpen {g : G K n | (g0⁻¹ * g).2 ∈ U} := hU.preimage (continuous_snd.comp cp)
  filter_upwards [o.mem_nhds (show (g0⁻¹ * g0).2 ∈ U by simp [U.one_mem])] with g hg
  have e : g = g0 * ((g0⁻¹ * g).1, 1) * (1, (g0⁻¹ * g).2) := by ext <;> simp
  simp only [Function.comp, Ψ]
  rw [← lieDerivative_mul_arch hs, ← fix_dX hf X _ hg, ← e]
theorem inf_succ : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact le_of_eq rfl
theorem smooth_lieDerivative (hs : Sm φ) (X : ArchimedeanMatrixAlgebra₂ K n) : Sm (dX X φ) := fun g => by
  have c := ((hs g).fderiv_of_isOpen isOpen_range_rI inf_succ).clm_apply (contDiffOn_id.mul (contDiffOn_const (c := X)))
  refine c.congr ?_
  rintro _ ⟨h, rfl⟩
  rw [localChart_matrixRealisation, lieDerivative_mul_arch hs]; rfl
theorem norm_iteratedFDeriv_mul_right_le (X : ArchimedeanMatrixAlgebra₂ K n) (m : ℕ) : ‖iteratedFDeriv ℝ m (fun M : ArchimedeanMatrixAlgebra₂ K n => M * X) 1‖ ≤ ‖X‖ := by
  let L := (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n)).flip X
  have hL : (fun M : ArchimedeanMatrixAlgebra₂ K n => M * X) = ⇑L := rfl
  rw [hL]
  rcases m with _ | m
  · rw [norm_iteratedFDeriv_zero]; exact le_of_eq (congrArg norm (one_mul X))
  · rw [← norm_iteratedFDeriv_fderiv]
    erw [show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv]
    rcases m with _ | m
    · erw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun M => by
        simpa [L, mul_comm] using norm_mul_le M X
    · erw [iteratedFDeriv_const_of_ne (by omega)]; simp
theorem sem_dX_of_sem_succ (hs : Sm φ) {k : ℕ} {B : ℝ} (h : RightDerivativesBounded₂ (k + 1) B φ) (X : ArchimedeanMatrixAlgebra₂ K n) :
    RightDerivativesBounded₂ k (2 ^ k * ‖X‖ * B) (dX X φ) := fun i hi g => by
  have so := isOpen_range_rI (K := K) (n := n)
  have hf := (hs g).fderivWithin so.uniqueDiffOn inf_succ
  have hg : ContDiffOn ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K n => M * X) (range rI) := contDiffOn_id.mul contDiffOn_const
  have eq : EqOn (lc (dX X φ) g) (fun M => ContinuousLinearMap.id ℝ _
      (fderivWithin ℝ (lc φ g) (range rI) M) (M * X)) (range rI) := by
    rintro _ ⟨h, rfl⟩
    simp only [ContinuousLinearMap.id_apply]
    rw [localChart_matrixRealisation, lieDerivative_mul_arch hs, fderivWithin_of_isOpen so ⟨h, rfl⟩]
  rw [← iteratedFDerivWithin_of_isOpen i so one_mem_range_matrixRealisation, iteratedFDerivWithin_congr eq one_mem_range_matrixRealisation]
  refine (ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear _ hf hg so.uniqueDiffOn one_mem_range_matrixRealisation
    (le_inf i)).trans ?_
  have b := RightDerivativesBounded.nn h
  refine (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
  rw [one_mul]
  refine (Finset.sum_le_sum fun j hj => ?_ : _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (B * ‖X‖)).trans ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [norm_iteratedFDerivWithin_fderivWithin so.uniqueDiffOn one_mem_range_matrixRealisation, iteratedFDerivWithin_of_isOpen _ so one_mem_range_matrixRealisation,
      iteratedFDerivWithin_of_isOpen _ so one_mem_range_matrixRealisation]
    exact mul_le_mul (h _ (by simp at hj; omega) g) (norm_iteratedFDeriv_mul_right_le X _) (norm_nonneg _) b
  · rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    have p : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hi
    nlinarith [norm_nonneg X, mul_nonneg b (norm_nonneg X)]
end RankinSelbergTheory.S1
