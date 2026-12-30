import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace ActionOperators

theorem int_right {k : GA r E → ℂ} (hk : Integrable k .haar) (w : Spectral.L2 r E) :
    Integrable (fun x => k x • Spectral.right x w) .haar := by
  refine Integrable.mono' (hk.norm.mul_const ‖w‖)
    (hk.aestronglyMeasurable.smul (Spectral.continuous_right w).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul, Spectral.norm_right]

theorem norm_int {k : GA r E → ℂ} (w : Spectral.L2 r E) :
    ‖∫ x, k x • Spectral.right x w ∂.haar‖ ≤ (∫ x, ‖k x‖ ∂.haar) * ‖w‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [norm_smul, Spectral.norm_right]
  rw [integral_mul_const]

theorem convolutionOperatorL2_apply {k : GA r E → ℂ} (hk : Integrable k .haar) (w : Spectral.L2 r E) :
    convolutionOperatorL2 k w = ∫ x, k x • Spectral.right x w ∂.haar := by
  have : ∃ A : Spectral.Op r E, ∀ w, A w = ∫ x, k x • Spectral.right x w ∂.haar := by
    refine ⟨LinearMap.mkContinuous
      { toFun := fun w => ∫ x, k x • Spectral.right x w ∂.haar
        map_add' := fun w y => ?_
        map_smul' := fun c w => ?_ } (∫ x, ‖k x‖ ∂.haar) norm_int, fun w => rfl⟩
    · rw [← integral_add (int_right hk w) (int_right hk y)]
      simp only [map_add, smul_add]
    · simp only [map_smul, RingHom.id_apply, ← integral_smul]
      congr 1; ext x; rw [smul_comm]
  exact Classical.epsilon_spec this w

theorem inner_convolutionOperatorL2 {k : GA r E → ℂ} (hk : Integrable k .haar) (y w : Spectral.L2 r E) :
    ⟪y, convolutionOperatorL2 k w⟫_ℂ = ∫ x, k x * ⟪y, Spectral.right x w⟫_ℂ ∂.haar := by
  rw [convolutionOperatorL2_apply hk, ← integral_inner (int_right hk w)]
  simp only [inner_smul_right]

theorem int_flip {k : GA r E → ℂ} (hk : Integrable k .haar) : Integrable (fun x => conj (k x⁻¹)) .haar := by
  have := (hk.comp_inv)
  exact (Complex.conjCLE.integrable_comp_iff (φ := fun x => k x⁻¹)).2 this

theorem int_mul {k f : GA r E → ℂ} (hk : Integrable k .haar) (hf : Bc f) (g : GA r E) :
    Integrable (fun x => k x * f (g * x)) .haar := by
  obtain ⟨hc, C, hC⟩ := hf
  exact hk.mul_bdd (c := C) (hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable (.of_forall fun x => hC _)

theorem le_act {k f : GA r E → ℂ} {C : ℝ} (hk : Integrable k .haar) (hf : IsUniformlyBoundedBy f C) : IsUniformlyBoundedBy (act k f) ((∫ x, ‖k x‖ ∂.haar) * C) := by
  intro g
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.norm.mul_const C) (.of_forall fun x => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

theorem isBoundedContinuous_act {k f : GA r E → ℂ} (hk : Integrable k .haar) (hf : Bc f) : Bc (act k f) := by
  obtain ⟨hc, C, hC⟩ := hf
  refine ⟨?_, _, le_act hk hC⟩
  refine continuous_of_dominated (bound := fun x => ‖k x‖ * C) (fun g => (int_mul hk ⟨hc, C, hC⟩ g).1)
    (fun g => .of_forall fun x => ?_) (hk.norm.mul_const C) (.of_forall fun x => continuous_const.mul (hc.comp (continuous_id.mul continuous_const)))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem aut_act {k f : GA r E → ℂ} (hk : Integrable k .haar) (hf : Aut f) : Aut (act k f) :=
  ⟨isBoundedContinuous_act hk hf.1, fun γ g => by simp only [act, mul_assoc, hf.2]⟩

theorem int_prod {k k' f : GA r E → ℂ} (hk : Integrable k .haar) (hk' : Integrable k' .haar) (hf : Bc f) :
    Integrable (fun p : GA r E × GA r E => k p.1 * k' p.2 * f (p.1 * p.2)) (Measure.haar.prod .haar) := by
  obtain ⟨hc, C, hC⟩ := hf
  exact (hk.mul_prod hk').mul_bdd (c := C) (hc.comp (continuous_fst.mul continuous_snd)).aestronglyMeasurable
    (.of_forall fun x => hC _)

theorem rep_act {k f : GA r E → ℂ} (hk : Integrable k .haar) (hf : Bc f) {w : Spectral.L2 r E} (hw : Spectral.Rep w f) :
    Spectral.Rep (convolutionOperatorL2 k w) (act k f) := by
  refine Spectral.rep_of_theta (isBoundedContinuous_act hk hf).1.locallyIntegrable fun κ hκ => ?_
  have hκi : Integrable (fun g => (κ g : ℂ)) .haar :=
    (Complex.continuous_ofReal.comp hκ.1).integrable_of_hasCompactSupport (hκ.2.comp_left Complex.ofReal_zero)
  rw [inner_convolutionOperatorL2 hk]
  simp_rw [fun x => (Spectral.nice hκ).inner (hw.right x), Complex.conj_ofReal, ← integral_const_mul, act,
    Complex.real_smul, ← integral_const_mul]
  have := integral_integral_swap (f := fun g x => (κ g : ℂ) * k x * f (g * x)) (int_prod hκi hk hf)
  simp only [mul_assoc] at this
  rw [this]
  congr 1; ext x; congr 1; ext g; ring

theorem star_convolutionOperatorL2 {k : GA r E → ℂ} (hk : Integrable k .haar) : star (convolutionOperatorL2 k) = convolutionOperatorL2 fun x => conj (k x⁻¹) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro y w
  rw [← inner_conj_symm, inner_convolutionOperatorL2 hk, inner_convolutionOperatorL2 (int_flip hk), ← integral_conj,
    ← integral_inv_eq_self (fun x => k x * ⟪y, Spectral.right x w⟫_ℂ)]
  congr 1; ext x
  rw [map_mul, Complex.conj_conj, inner_conj_symm, ← Spectral.unitary_right x, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem norm_convolutionOperatorL2_le {k : GA r E → ℂ} (hk : Integrable k .haar) : ‖convolutionOperatorL2 k‖ ≤ ∫ x, ‖k x‖ ∂.haar :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) fun w => by
    rw [convolutionOperatorL2_apply hk]; exact norm_int w

end ActionOperators
open ActionOperators in
theorem s_act : St_act E := fun _ _ hk =>
  ⟨norm_convolutionOperatorL2_le hk, star_convolutionOperatorL2 hk, fun _ hf => ⟨isBoundedContinuous_act hk hf, fun _ hw => rep_act hk hf hw⟩⟩

end GeneralLinearForms.Arcs
