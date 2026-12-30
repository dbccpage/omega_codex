import Gln.Functoriality.TensorProducts.WhittakerFamilies.GodementStep
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.A
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral CyclicBaseChange.I.GodementUniformBounds
open SymplecticTransfer (UniT rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section avg
variable {Y : Type} [TopologicalSpace Y] {b : Bool} {V : Y → Fn 𝕜 n} [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [SFinite ν] {κ : Y → ℂ}
theorem k_zero {y : Y} (hy : y ∉ tsupport κ) : κ y = 0 := image_eq_zero_of_notMem_tsupport hy
theorem whittaker_integral_family (hV : Fam b V) (hκ : Continuous κ) (hs : HasCompactSupport κ) :
    ∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge b α fun g => ∫ y, κ y * V y g ∂ν := by
  obtain ⟨β, β0, hB, -⟩ := fam_bd hV hs
  have ik : Integrable κ ν := hκ.integrable_of_hasCompactSupport hs
  have bd : ∀ N, ∃ B : ℝ, ∀ g, ‖∫ y, κ y * V y g ∂ν‖ ≤ B * gg β N g := fun N => by
    obtain ⟨B, hB⟩ := hB N
    refine ⟨(∫ y, ‖κ y‖ ∂ν) * |B|, fun g => ?_⟩
    refine (norm_integral_le_of_norm_le (ik.norm.mul_const (|B| * gg β N g)) (.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · by_cases hy : y ∈ tsupport κ
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB y hy g).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)))
          (norm_nonneg _)
      · rw [k_zero hy]; simp
    · rw [integral_mul_const]; ring
  refine ⟨β, β0, ⟨?_, fun u hu g => ?_, fun ε hε N => ?_⟩⟩
  · exact continuousOn_univ.1 (continuousOn_integral_of_compact_support (k := tsupport κ) hs
      ((hκ.comp continuous_snd).mul (hV.cont.comp continuous_swap)).continuousOn fun p y _ hy => by simp [k_zero hy])
  · show ∫ y, κ y * V y (u * g) ∂ν = _
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only [hV.ne y u hu g]; ring)
  · obtain ⟨B, hB⟩ := bd N
    exact ⟨|B|, fun g => (hB g).trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (gauge_mono_exponent (by linarith) N g) (abs_nonneg B)))⟩
theorem godement_integral_comm (hV : Fam b V) (hκ : Continuous κ) (hs : HasCompactSupport κ) (C : CF 𝕜) (i : C.I) (u : ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1))
    (g : G 𝕜 (n + 1)) : God b (C.ch i u) (fun h => ∫ y, κ y * V y h ∂ν) Φ g = ∫ y, κ y * God b (C.ch i u) (V y) Φ g ∂ν := by
  obtain ⟨β, β0, hB, -⟩ := fam_bd hV hs
  have ik : Integrable κ ν := hκ.integrable_of_hasCompactSupport hs
  obtain ⟨D, iD, hD⟩ := integral_dominated_uniform_family CyclicBaseChange.I.hI b (abs_nonneg u.re) Φ (ContinuousMatrixHeight g) (tsupport κ) V hB
  have hI : ∀ h, I b (C.ch i u) (fun h => ∫ y, κ y * V y h ∂ν) Φ g h = ∫ y, κ y * I b (C.ch i u) (V y) Φ g h ∂ν := fun h => by
    show GodementInnerIntegral b Φ h g * (∫ y, κ y * V y h⁻¹ ∂ν) * (C.ch i u (dt h) * ab (dt h) (((n : ℂ) - 1) / 2)) =
      ∫ y, κ y * (GodementInnerIntegral b Φ h g * V y h⁻¹ * (C.ch i u (dt h) * ab (dt h) (((n : ℂ) - 1) / 2))) ∂ν
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y => by ring)
  have F : Integrable (Function.uncurry fun (h : G 𝕜 n) (y : Y) => κ y * I b (C.ch i u) (V y) Φ g h) ((μG 𝕜 n).prod ν) := by
    refine (iD.mul_prod ik.norm).mono' ?_ (.of_forall fun p => ?_)
    · unfold I
      refine Continuous.aestronglyMeasurable ?_
      exact (hκ.comp continuous_snd).mul ((((continuous_Fy b Φ).comp (continuous_fst.prodMk continuous_const)).mul
        (hV.cont.comp (continuous_snd.prodMk continuous_fst.inv))).mul (((XC_ch_re C i u).dt.comp continuous_fst).mul
          ((ab_cont _).comp continuous_fst)))
    · obtain ⟨h, y⟩ := p
      show ‖κ y * I b (C.ch i u) (V y) Φ g h‖ ≤ D h * ‖κ y‖
      by_cases hy : y ∈ tsupport κ
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hD g le_rfl y hy _ _ (XC_ch_re C i u) le_rfl h) (norm_nonneg _)
      · rw [k_zero hy]; simp
  rw [godement_eq_integral, integral_congr_ae (.of_forall hI), integral_integral_swap F, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show C.ch i u (dt g) * ab (dt g) (n / 2) * ∫ x, κ y * I b (C.ch i u) (V y) Φ g x ∂μG 𝕜 n = κ y * God b (C.ch i u) (V y) Φ g
  rw [godement_eq_integral, integral_const_mul]
  ring
end avg
end FontaineMazurTheory.Z.A
namespace FontaineMazurTheory.Z
theorem whittakerFamilyProperties_holds : FamilyClosure := by
  intro 𝕜 _ C n b Y _ _ _ V hV
  refine ⟨fun i u Φ hu => A.whittakerFamily_godement hV C i Φ hu, fun x hx => A.fam_rt_of_continuous hV hx, A.whittakerFamily_tilde hV,
    fun i Φ γ u hγ hu hd g => A.differentiable_godement_family hV C i Φ hγ hu hd g, fun ν _ _ κ hκ hs => ⟨A.whittaker_integral_family hV hκ hs,
      fun i u Φ g => A.godement_integral_comm hV hκ hs C i u Φ g⟩⟩
end FontaineMazurTheory.Z
