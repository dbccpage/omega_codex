import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.OrthogonalVanishing
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel
import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ClassInnerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

section gen
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem int_mul (μ : Measure X) {w : X → ℂ} (hw : Integrable w μ) (v : X →ᵇ ℂ) : Integrable (fun x => w x * v x) μ :=
  hw.mul_bdd (c := ‖v‖) v.continuous.aestronglyMeasurable (Eventually.of_forall fun x => v.norm_coe_le_norm x)

def pr (μ : Measure X) (w : X → ℂ) (hw : Integrable w μ) : (X →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, w x * v x ∂μ
      map_add' := fun v v' => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
        exact integral_add (int_mul μ hw v) (int_mul μ hw v')
      map_smul' := fun c v => by
        simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1; funext x; ring }
    (∫ x, ‖w x‖ ∂μ) (fun v => by
      show ‖∫ x, w x * v x ∂μ‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine integral_mono (int_mul μ hw v).norm (hw.norm.mul_const _) fun x => ?_
      show ‖w x * v x‖ ≤ ‖w x‖ * ‖v‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm x) (norm_nonneg _))

theorem pr_apply_eq_integral (μ : Measure X) (w : X → ℂ) (hw : Integrable w μ) (v : X →ᵇ ℂ) : pr μ w hw v = ∫ x, w x * v x ∂μ := rfl

theorem integrable_conj_boundedContinuous (μ : Measure X) [IsFiniteMeasure μ] (u : X →ᵇ ℂ) : Integrable (fun x => conj (u x)) μ := by
  refine Integrable.of_bound (C := ‖u‖) (Complex.continuous_conj.comp u.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [RCLike.norm_conj]; exact u.norm_coe_le_norm x
end gen

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fourierCoeff_rightTranslate [AdeleTopologyProperties k] (c : k) (φ : G k n → ℂ) (y : G k n) (j : ℕ) : coF c (fun g => φ (g * y)) j = fun g => coF c φ j (g * y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    simp only [coF, ih, step, mul_assoc]

theorem co_tr [AdeleTopologyProperties k] (c : k) (v : AdelicBoundedContinuous k n) (y g : G k n) : co c 0 (RightTranslationOperator₂ y v) g = co c 0 v (g * y) :=
  congrFun (fourierCoeff_rightTranslate c v y _) g

theorem fourierCoeff_zero [AdeleTopologyProperties k] (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    simp [coF, ih, step, avg]

theorem rightTranslate_rightTranslate₁₃ (y y' : G k n) (v : AdelicBoundedContinuous k n) : RightTranslationOperator₂ y (RightTranslationOperator₂ y' v) = RightTranslationOperator₂ (y * y') v := by
  ext g
  show v (g * y * y') = v (g * (y * y'))
  rw [mul_assoc]

theorem rightTranslate_one₁₇ (v : AdelicBoundedContinuous k n) : RightTranslationOperator₂ 1 v = v := by
  ext g
  show v (g * 1) = v g
  rw [mul_one]

theorem sd_vol : IsSelfDualMeasure (volume : Measure ℝ) := by
  refine ⟨inferInstance, ?_⟩
  have : dd ℝ = 1 := by simp [dd]
  simp only [this, Nat.cast_one, mul_one, Real.norm_eq_abs, sq_abs]
  have h := integral_gaussian Real.pi
  rw [div_self Real.pi_ne_zero, Real.sqrt_one] at h
  exact h

theorem rightTranslate_mem_induced {L : List CharacterEntry} {F : GL (Fin n) ℝ → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) (g₀ : GL (Fin n) ℝ) : (fun x => F (x * g₀)) ∈ NormalisedPrincipalSeries L := by
  refine ⟨fun g => ?_, fun y t g hy => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := hF.1 g
    refine ⟨fun x => Φ (Matrix.of x * g₀.val), ?_, fun h => ?_⟩
    · refine h1.comp (t := {x | (Matrix.of x).det ≠ 0}) ?_ fun x hx => ?_
      · have : ContDiff ℝ ∞ fun x : Fin n → Fin n → ℝ => (fun a b => (Matrix.of x * g₀.val) a b : Fin n → Fin n → ℝ) := by
          refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
          simp only [mul_apply, of_apply]
          refine ContDiff.sum fun c _ => ?_
          exact ((contDiff_apply_apply ℝ ℝ a c)).mul contDiff_const
        exact this.contDiffOn
      · show (Matrix.of x * g₀.val).det ≠ 0
        rw [det_mul]
        exact mul_ne_zero hx ((Matrix.isUnit_iff_isUnit_det _).1 g₀.isUnit).ne_zero
    · have := h2 (h * g₀)
      simp only [MonoidHom.id_apply] at this ⊢
      rw [mul_assoc, this]; rfl
  · show F (y * dg t * g * g₀) = _ * F (g * g₀)
    rw [mul_assoc (y * dg t), hF.2 y t _ hy]

theorem wf_tr (c : ℝ) (L : List CharacterEntry) (F : GL (Fin n) ℝ → ℂ) (g g₀ : GL (Fin n) ℝ) :
    Wf volume c L (fun x => F (x * g₀)) g = Wf volume c L F (g * g₀) := by
  simp only [Wf, mul_assoc]

end GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart
