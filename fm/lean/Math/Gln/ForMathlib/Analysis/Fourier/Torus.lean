import Gln.ForMathlib.Analysis.Mellin.Basic
import Gln.ForMathlib.Complex.Holomorphic.Osgood
import Gln.ForMathlib.LinearAlgebra.Rank.Basic
later_mathlib

open Complex Matrix MeasureTheory
open scoped FourierTransform Real

noncomputable section

variable {ι : Type*} [Fintype ι]

namespace TorusFourier

open UnitAddTorus

variable {F : (ι → ℝ) → ℂ}

def IsPeriodic {β : Type} (F : (ι → ℝ) → β) : Prop :=
  ∀ n : ι → ℤ, Function.Periodic F (Int.cast ∘ n)

def coeff (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ι → ℝ) 1, 𝐞 (-∑ i, n i * t i) * F t

theorem coeff_add {G : (ι → ℝ) → ℂ} (hF : Continuous F) (hG : Continuous G) (n : ι → ℤ) :
    coeff (F + G) n = coeff F n + coeff G n := by
  simp only [coeff, Pi.add_apply, mul_add]
  apply integral_add <;> apply Continuous.integrableOn_Icc <;> fun_prop

theorem coeff_smul (a : ℂ) (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : coeff (a • F) n = a * coeff F n := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]

theorem mFourier_coe (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i ↦ t i) = 𝐞 (∑ i, n i * t i) := by
  simp [mFourier, Real.fourierChar_apply, mul_comm _ I, Finset.mul_sum, exp_sum, mul_assoc]

theorem isPeriodic_fourierChar (n : ι → ℤ) :
    IsPeriodic fun t : ι → ℝ ↦ (𝐞 (-∑ i, n i * t i) : ℂ) := fun m t ↦ by
  simp only [AddChar.map_neg_eq_inv, Circle.coe_inv, ← mFourier_coe]
  simp

omit [Fintype ι] in
theorem IsPeriodic.exists_eq_comp {E : Type} [Zero E] {F : (ι → ℝ) → E} (periodic : IsPeriodic F) :
    ∃ G : UnitAddTorus ι → E, F = fun t ↦ G fun i ↦ t i := by
  refine (Function.factorsThrough_iff (f := fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle)) F).1
    fun x y eq ↦ ?_
  have integral (i : ι) : ∃ n : ℤ, (n : ℝ) = -x i + y i := by
    simpa [AddSubgroup.mem_zmultiples_iff] using QuotientAddGroup.eq.1 (congrFun eq i)
  choose n hn using integral
  simpa [Pi.add_def, hn] using (periodic n x).symm

section Integral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] in
theorem IsPeriodic.exists_forall_le {β : Type} [LinearOrder β] [TopologicalSpace β]
    [ClosedIicTopology β] {F : (ι → ℝ) → β} (periodic : IsPeriodic F) (hF : Continuous F) :
    ∃ x, ∀ y, F x ≤ F y := by
  obtain ⟨x, -, least⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hF.continuousOn
  refine ⟨x, fun y ↦ ?_⟩
  rw [← (periodic fun i ↦ ⌊y i⌋).sub_eq y]
  exact least ⟨fun i ↦ Int.fract_nonneg (y i), fun i ↦ (Int.fract_lt_one (y i)).le⟩

omit [Fintype ι] in
theorem IsPeriodic.exists_norm_le {β : Type} [SeminormedAddGroup β] {F : (ι → ℝ) → β}
    (periodic : IsPeriodic F) (hF : Continuous F) : ∃ C, ∀ x, ‖F x‖ ≤ C :=
  (exists_forall_le (β := ℝᵒᵈ) (fun n ↦ (periodic n).comp norm) hF.norm).elim fun _ le ↦ ⟨_, le⟩

theorem integral_cube_eq_integral_torus (G : UnitAddTorus ι → E) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, G (fun i ↦ t i) =
      ∫ x, G x ∂.pi fun _ ↦ AddCircle.haarAddCircle := by
  refine (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm.trans ?_
  simpa [Set.pi, volume_pi] using! (integral_preimage G 0).symm

open Matrix.Module in
theorem IsPeriodic.integral_comp_mulVec_add [DecidableEq ι] {F : (ι → ℝ) → E}
    (periodic : IsPeriodic F) {A : Matrix ι ι ℤ} (hA : IsUnit A) (v : ι → ℝ) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, F (A.map (↑) *ᵥ t + v) = ∫ t in Set.Icc (0 : ι → ℝ) 1, F t := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  let haar : Measure (UnitAddTorus ι) := .pi fun _ ↦ AddCircle.haarAddCircle
  let L : UnitAddTorus ι ≃+ UnitAddTorus ι := DistribMulAction.toAddEquiv _ hA.unit
  have L_apply (x : UnitAddTorus ι) : L x = fun i ↦ ∑ j, A i j • x j := rfl
  have continuous : Continuous L := by
    rw [funext L_apply]
    fun_prop
  have preserving : MeasurePreserving L haar haar :=
    L.toAddMonoidHom.measurePreserving continuous L.surjective rfl
  calc _ = ∫ t in Set.Icc (0 : ι → ℝ) 1, G (L (fun i ↦ t i) + fun i ↦ (v i : UnitAddCircle)) := by
        simp [L_apply, mulVec, dotProduct, Pi.add_def, ← zsmul_eq_mul]
    _ = ∫ x, G (L x + fun i ↦ (v i : UnitAddCircle)) ∂haar :=
        integral_cube_eq_integral_torus fun x ↦ G (L x + _)
    _ = ∫ x, G (x + fun i ↦ (v i : UnitAddCircle)) ∂haar :=
        preserving.integral_comp (continuous.measurableEmbedding L.injective) fun x ↦ G (x + _)
    _ = _ := by rw [integral_add_right_eq_self, integral_cube_eq_integral_torus]

theorem _root_.Real.integral_cube_tsum_translate [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : Integrable f) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, ∑' n : ι → ℤ, f (fun i => x i + n i) = ∫ x, f x := by
  classical
  let cube : Set (ι → ℝ) := .pi .univ fun _ => .Ico 0 1
  have measurable : MeasurableSet cube := .univ_pi fun _ => measurableSet_Ico
  have mem_iff (x : ι → ℝ) (n : ι → ℤ) : x - Int.cast ∘ n ∈ cube ↔ n = fun i => ⌊x i⌋ := by
    simp [cube, funext_iff, eq_comm (a := n _), Int.floor_eq_iff, sub_lt_iff_lt_add']
  have tiling :
      (Measure.sum fun n : ι → ℤ => (volume.restrict cube).map (· + Int.cast ∘ n)) = volume := by
    rw [← withDensity_indicator_one measurable]
    exact sum_map_add_withDensity_of_tsum_eq_one _ (measurable_one.indicator measurable)
      (by simp [Set.indicator_apply, mem_iff])
  exact (setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc).symm.trans
    (hf.tsum_comp_of_sum_map_eq (fun _ => measurableEmbedding_addRight _) tiling).2

end Integral

theorem IsPeriodic.coeff_comp_add (periodic : IsPeriodic F) (s : ι → ℝ) (n : ι → ℤ) :
    coeff (fun t ↦ F (t + s)) n = 𝐞 (∑ i, n i * s i) * coeff F n := by
  classical
  have twisted : IsPeriodic fun t ↦ 𝐞 (-∑ i, n i * t i) * F t :=
    fun m ↦ (isPeriodic_fourierChar n m).mul (periodic m)
  rw [coeff, coeff, ← twisted.integral_comp_mulVec_add isUnit_one s, ← integral_const_mul]
  simp [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, mul_add, Finset.sum_add_distrib]

theorem coeff_comp_coe (G : UnitAddTorus ι → ℂ) :
    coeff (fun t ↦ G fun i ↦ t i) = mFourierCoeff G := funext fun n ↦ by
  simpa [coeff, mFourier_coe] using! integral_cube_eq_integral_torus fun x ↦ mFourier (-n) x * G x

theorem IsPeriodic.hasSum_coeff (periodic : IsPeriodic F) (hF : Continuous F)
    (summable : Summable (coeff F)) (t : ι → ℝ) :
    HasSum (fun n ↦ coeff F n * 𝐞 (∑ i, n i * t i)) (F t) := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  have continuous : Continuous G := (IsOpenQuotientMap.piMap fun _ ↦
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 hF
  rw [coeff_comp_coe] at summable ⊢
  simpa [mFourier_coe] using
    hasSum_mFourier_series_apply_of_summable (f := ⟨G, continuous⟩) summable fun i ↦ t i

theorem exists_mFourierCoeff_eq {c : (ι → ℤ) → ℂ} (hc : Summable c) :
    ∃ G : C(UnitAddTorus ι, ℂ), mFourierCoeff G = c ∧
      ∀ t : ι → ℝ, ∑' n, c n * 𝐞 (∑ i, n i * t i) = G fun i ↦ t i := by
  classical
  obtain ⟨G, series⟩ : Summable fun n ↦ c n • mFourier n :=
    .of_norm (by simpa [norm_smul, mFourier_norm] using hc.norm)
  refine ⟨G, funext fun m ↦ ?_, fun t ↦ by
    simpa [← mFourier_coe] using (series.mapL (ContinuousMap.evalCLM ℂ _)).tsum_eq⟩
  let toL2 := ContinuousMap.toLp (E := ℂ) 2 (.pi fun _ : ι ↦ AddCircle.haarAddCircle (T := 1)) ℂ
  have inL2 : HasSum (fun n ↦ c n • mFourierLp 2 n) (toL2 G) := series.mapL toL2
  calc _ = inner ℂ (mFourierLp 2 m) (toL2 G) := by
        rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply,
          coe_mFourierBasis]
        rfl
    _ = ∑' n, inner ℂ (mFourierLp 2 m) (c n • mFourierLp 2 n) :=
        (inL2.mapL (innerSL ℂ (mFourierLp 2 m))).tsum_eq.symm
    _ = c m := by simp [inner_smul_right, orthonormal_iff_ite.1 orthonormal_mFourier]

theorem coeff_tsum {c : (ι → ℤ) → ℂ} (hc : Summable c) (m : ι → ℤ) :
    coeff (fun t ↦ ∑' n, c n * 𝐞 (∑ i, n i * t i)) m = c m := by
  obtain ⟨G, rfl, value⟩ := exists_mFourierCoeff_eq hc
  rw [funext value, coeff_comp_coe]

theorem integral_norm_tsum_sq {c : (ι → ℤ) → ℂ} (hc : Summable c) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, ‖∑' n, c n * 𝐞 (∑ i, n i * t i)‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := by
  obtain ⟨G, rfl, value⟩ := exists_mFourierCoeff_eq hc
  simp only [value]
  rw [integral_cube_eq_integral_torus (‖G ·‖ ^ 2), ← funext (mFourierCoeff_toLp G),
    (hasSum_sq_mFourierCoeff _).tsum_eq]
  exact integral_congr_ae <|
    (G.coeFn_toLp (𝕜 := ℂ) (p := 2) (.pi fun _ ↦ AddCircle.haarAddCircle)).symm.fun_comp (‖·‖ ^ 2)

end TorusFourier

end
