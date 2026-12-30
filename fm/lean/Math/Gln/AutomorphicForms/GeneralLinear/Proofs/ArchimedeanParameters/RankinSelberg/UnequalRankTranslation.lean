import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankHypotheses
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerTestVector.Equivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.PairIntegralUnequalRank (AA RestrictedProductIntegrand half_coefficients_cusp_upperBlock rel th_meas th_inv th_bd hasAllGauges_mul_of_norm_le co_le co_cont)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm mul_comm_of_components_eq_one)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem upper_left_embedding_arch_embedding (Mt : St_mat) (C : AdelicGLComponentProperties k m) (C' : AdelicGLComponentProperties k n) (h : m ≤ n) (x : GL (Fin m) (EE k)) : up h (jE x : G k m) = jE (up h x) := by
  refine C'.ext _ _ ?_ fun v => ?_
  · rw [ginf_up_comm Mt, (C.jE x).1, (C'.jE _).1]
  · rw [gv_up_comm Mt, (C.jE x).2 v, (C'.jE _).2 v, map_one]

theorem place_component_upper_left_embedding {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (Mt : St_mat) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (h : m ≤ n) (x : GL (Fin m) (EE k)) :
    A.gI i (up h x) = up h (A.gI i x) := ((Mt (EE k) n).map _ _).2.1 m h x

theorem diagonal_unit_one_of_commRing {R : Type} [CommRing R] : dg (1 : Fin n → Rˣ) = 1 := Units.ext (by simp [dg])

theorem isChar_one : IsChar (1 : (Ad k)ˣ →* ℂ) := ⟨continuous_const, fun z => by simp, fun x => rfl⟩
theorem characterAt_one₂ (u : Pl k) : IsUnramifiedWithValueAt (1 : (Ad k)ˣ →* ℂ) u 1 := fun _ j _ => by simp

theorem base_one (c : k) (D : (Ad k)ˣ) (S : Set (Pl k)) (h : ∀ u ∉ S, ‖pv u (algebraMap k _ c)‖ = ‖pv u D.val‖) : Base c D S (1 : Fin n → (Ad k)ˣ) := by
  intro i
  refine ⟨by simp, fun v _ => by simp, fun _ v hv => ?_⟩
  have : (rt (1 : Fin n → (Ad k)ˣ) i) = 1 := by unfold rt; split_ifs <;> simp
  rw [this, Units.val_one, mul_one]; exact h v hv

theorem loc_tr (C : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (t : Fin m → (Ad k)ˣ) (κ : ℝ) (H : G k m → ℂ) (E : Pl k → ℂ → ℂ) (x₀ : GL (Fin m) (EE k))
    (h : Loc S t κ (fun g => H (g * jE x₀)) E) : Loc S t κ H E := by
  intro v hv
  obtain ⟨ϖ, c, h1, h2, h3⟩ := h v hv
  refine ⟨ϖ, c, h1, fun g l hg => ?_, h3⟩
  have := h2 (g * (jE x₀)⁻¹) l (by rw [map_mul, map_inv, (C.jE x₀).2 v, inv_one, mul_one]; exact hg)
  simpa [mul_assoc] using this

theorem aW_one_eq_coeff_upper_left [AdeleTopologyProperties k] (h : m ≤ n) (w : AdelicBoundedContinuous k n) (p : ℕ) (g : G k m) : cutoffCoefficient h w (fun _ => 1) (fun _ => True) p g = co 1 p w (up h g) := by
  simp [cutoffCoefficient]

theorem AA_one_eq_mul_coeff [AdeleTopologyProperties k] (h : m ≤ n) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (p : ℕ) :
    AA h w φ' 1 p = fun g => cutoffCoefficient h w (fun _ => 1) (fun _ => True) p g * co (-1) p φ' g := by
  funext g; simp [AA, cutoffCoefficient]

theorem tower_of_cuspidal [AdeleTopologyProperties k] (hm : St_mat) (h3 : CoefficientColumnMeanZero) (hP : ProductOfCoefficientTowers) (hh : St_half) (h : m ≤ n) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (hw : IsCuspidalFunction₂ w) (hφ : IsCuspidalFunction₂ φ') :
    Tow (AA h w φ' 1) := by
  have hb : Half (-1) fun p (g : G k m) => co (-1) p φ' g := by
    have := hh k m m le_rfl (-1) (fun _ => φ') continuous_const (fun _ => hφ.1)
    simpa only [(hm (Ad k) m).reductionTheoryField1.1] using this
  have := hP k m _ _ (half_coefficients_cusp_upperBlock hh h w hw) hb (fun p hp hp0 g => h3 k m (-1) φ' hφ p g hp0 hp)
  have e : AA h w φ' 1 = fun p g => co 1 p w (up h g) * co (-1) p φ' g := by
    funext p g; simp [AA]
  rw [e]; exact this

theorem coeff_right_translate_apply [AdeleTopologyProperties k] (h1 : St_co1) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) (y g : G k n) : co c p (RightTranslationOperator₂ y φ) g = co c p φ (g * y) :=
  (h1 k n c).rt p φ y g

section
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜]
theorem IN_zero (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (F : GL (Fin n) 𝕜 → ℂ) (h : ∀ x, F x = 0) : ArchimedeanWhittaker.UnipotentQuotientIntegral₄ μ ν F = 0 := by
  unfold ArchimedeanWhittaker.UnipotentQuotientIntegral₄ ArchimedeanWhittaker.inI
  simp [h]
end

end GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue
