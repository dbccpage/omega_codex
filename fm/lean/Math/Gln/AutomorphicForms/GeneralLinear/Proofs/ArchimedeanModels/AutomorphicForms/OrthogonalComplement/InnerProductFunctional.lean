import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels

open Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology

namespace GeneralLinearForms.Proofs₂.InnerProductFunctional
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem intg [IsFiniteMeasure (mu0 k n)] (a b : AdelicBoundedContinuous k n) : Integrable (fun g => a g * conj (b g)) (mu0 k n) := by
  have h : (fun g => a g * conj (b g)) = fun g => (a * (star b)) g := by
    funext g; simp
  rw [h]
  exact BoundedContinuousFunction.integrable _ _

theorem innerProduct_sub_left₂ [IsFiniteMeasure (mu0 k n)] (a a' b : AdelicBoundedContinuous k n) : ip ((a - a' : AdelicBoundedContinuous k n) : G k n → ℂ) b = ip (a : G k n → ℂ) b - ip (a' : G k n → ℂ) b := by
  unfold ip
  rw [← integral_sub (intg a b) (intg a' b)]
  congr 1; funext g; simp [sub_mul]

theorem conj_innerProduct (a b : AdelicBoundedContinuous k n) : conj (ip (a : G k n → ℂ) b) = ip (b : G k n → ℂ) a := by
  unfold ip
  rw [← integral_conj]
  congr 1; funext g; simp [mul_comm]

theorem i2 [IsFiniteMeasure (mu0 k n)] (a : AdelicBoundedContinuous k n) : Integrable (fun g => ‖a g‖ ^ 2) (mu0 k n) := by
  have h := (intg a a).norm
  refine h.congr (Filter.Eventually.of_forall fun g => ?_)
  simp [sq]

theorem i11 [IsFiniteMeasure (mu0 k n)] (a v : AdelicBoundedContinuous k n) : Integrable (fun g => ‖a g‖ * ‖v g‖) (mu0 k n) := by
  have h := (intg a v).norm
  refine h.congr (Filter.Eventually.of_forall fun g => ?_)
  simp

theorem cs [IsFiniteMeasure (mu0 k n)] (a v : AdelicBoundedContinuous k n) : ‖ip (a : G k n → ℂ) v‖ ^ 2 ≤ n2 (v : G k n → ℂ) * n2 (a : G k n → ℂ) := by
  set B := ∫ g, ‖a g‖ * ‖v g‖ ∂mu0 k n with hB
  have h1 : ‖ip (a : G k n → ℂ) v‖ ≤ B := by
    unfold ip
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext g; simp
  have hq : ∀ t : ℝ, 0 ≤ n2 (v : G k n → ℂ) * (t * t) + (-2 * B) * t + n2 (a : G k n → ℂ) := by
    intro t
    have h2 : ∫ g, (‖a g‖ - t * ‖v g‖) ^ 2 ∂mu0 k n = n2 (v : G k n → ℂ) * (t * t) + (-2 * B) * t + n2 (a : G k n → ℂ) := by
      have e : (fun g => (‖a g‖ - t * ‖v g‖) ^ 2) = fun g => (‖v g‖ ^ 2 * (t * t) + (‖a g‖ * ‖v g‖) * (-2 * t)) + ‖a g‖ ^ 2 := by
        funext g; ring
      have hA : Integrable (fun g => ‖v g‖ ^ 2 * (t * t)) (mu0 k n) := (i2 v).mul_const _
      have hBi : Integrable (fun g => ‖a g‖ * ‖v g‖ * (-2 * t)) (mu0 k n) := (i11 a v).mul_const _
      have hAB : Integrable (fun g => ‖v g‖ ^ 2 * (t * t) + ‖a g‖ * ‖v g‖ * (-2 * t)) (mu0 k n) := hA.add hBi
      rw [e, integral_add hAB (i2 a), integral_add hA hBi, integral_mul_const, integral_mul_const]
      unfold n2; rw [hB]; ring
    rw [← h2]
    exact integral_nonneg fun g => sq_nonneg _
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hB0 : 0 ≤ B := integral_nonneg fun g => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have : B ^ 2 ≤ n2 (v : G k n → ℂ) * n2 (a : G k n → ℂ) := by nlinarith
  calc ‖ip (a : G k n → ℂ) v‖ ^ 2 ≤ B ^ 2 := by gcongr
    _ ≤ _ := this

noncomputable def Lam [IsFiniteMeasure (mu0 k n)] (v : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ where
  toFun b := ip (b : G k n → ℂ) v
  map_add' a b := by
    unfold ip
    rw [← integral_add (intg a v) (intg b v)]
    congr 1; funext g; simp [add_mul]
  map_smul' c a := by
    unfold ip
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; funext g; simp [mul_assoc]

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.SliceMeasureIntegration → LevelConvolutionPreservesSpace → LevelConvolutionSymmetric → LevelConvolutionRieszRepresentation → LevelConvolutionUniformApproximation → ClosedInvariantSpaceEqOfOrthogonal := by
  intro slz oM oS oR oA k _ _ _ _ f M 𝒰 𝒰₀ hU hU₀ hle hperp
  haveI : IsFiniteMeasure (mu0 k f.n) := (slz k f.n f.pos).1
  refine le_antisymm hle fun v hv => ?_
  have key : ∀ α : G k f.n → ℝ, GeneralLinearForms.KernelsHeckeCharacters.Ker M α → ∀ w : AdelicBoundedContinuous k f.n, (w : G k f.n → ℂ) = cv α v → w ∈ 𝒰₀ := by
    intro α hα w hw
    obtain ⟨p, hp, hpe⟩ := oR k f M 𝒰₀ α hU₀ hα (Lam v) ⟨n2 (v : G k f.n → ℂ), fun b _ => cs b v⟩
    obtain ⟨w', hw', hwe⟩ := oM k f M 𝒰 α hU hα v hv
    have hww : w = w' := by ext g; exact congrFun (hw.trans hwe.symm) g
    have hz : w - p = 0 := by
      refine hperp _ (𝒰.sub_mem (hww ▸ hw') (hle hp)) fun b hb => ?_
      obtain ⟨b', _, hbe⟩ := oM k f M 𝒰₀ α hU₀ hα b hb
      have h1 : ip (b' : G k f.n → ℂ) v = ip (b : G k f.n → ℂ) p := hpe b hb b' hbe
      have h2 : ip (cv α b) v = ip (b : G k f.n → ℂ) (cv α v) := oS k f M 𝒰 α hU hα b (hle hb) v hv
      rw [innerProduct_sub_left₂, sub_eq_zero, ← conj_innerProduct b w, ← conj_innerProduct b p, hw, ← h2, ← hbe, h1]
    rw [sub_eq_zero.1 hz]; exact hp
  refine hU₀.1.closure_subset_iff.2 le_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨α, c, hα, hc⟩ := oA k f M 𝒰 hU v hv (ε / 2) (by positivity)
  obtain ⟨w, _, hw⟩ := oM k f M 𝒰 α hU hα v hv
  refine ⟨(c : ℂ) • w, 𝒰₀.smul_mem _ (key α hα w hw), ?_⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun g => ?_) (half_lt_self hε)
  have h3 := hc g
  rw [← congrFun hw g] at h3
  rw [dist_comm, dist_eq_norm]
  simpa using h3

end GeneralLinearForms.Proofs₂.InnerProductFunctional
