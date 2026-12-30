import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.WeightTorusTranslate

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def hh (φ : G k n → ℂ) (τ : G k n) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (σ : ℝ) (g : G k n) : ℝ≥0∞ :=
  ‖co 1 0 φ (τ * g)‖ₑ ^ 2 * wt M F (lastRow₄ g) * ENNReal.ofReal (Real.exp (σ * lnd g))

theorem integral_eq_lintegral_integrand (φ : G k n → ℂ) (τ : G k n) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (E : Set (G k n)) (σ : ℝ) :
    UnfoldedWhittakerSquareIntegral φ τ M F E σ = ∫⁻ g in E, hh φ τ M F σ g ∂qm k n 0 := rfl

theorem hh_ne_top (φ : G k n → ℂ) (τ : G k n) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (σ : ℝ) (g : G k n) :
    hh φ τ M F σ g ≠ ⊤ := by
  unfold hh wt
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) ?_) ENNReal.ofReal_ne_top
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem measurable_translatedIntegrand (hb : AdeleComponentProperties k) (ho : OmApi k n) (h1 : CoefficientOperatorProperties k n 1) (φ : AdelicBoundedContinuous k n) (τ : G k n) (M : (Ad k)ˣ)
    (F : (Fin n → EE k) → ℝ) (hF : Continuous F) (σ : ℝ) : Measurable (hh φ τ M F σ) := by
  obtain ⟨L, _, hL⟩ := h1.clm 0
  have cW : Continuous (co 1 0 φ) := by rw [← hL φ]; exact (L φ).continuous
  have m1 : Measurable fun g : G k n => ‖co 1 0 φ (τ * g)‖ₑ ^ 2 :=
    ((cW.comp (continuous_const.mul continuous_id)).enorm.measurable).pow_const 2
  have m2 : Measurable fun g : G k n => wt M F (lastRow₄ g) := by
    unfold wt
    refine Measurable.ite (((cut_clopen hb M).preimage continuous_lastRow_adelic).isOpen.measurableSet) ?_ measurable_const
    have c2 : Continuous fun g : G k n => F (pinf ∘ lastRow₄ g) :=
      hF.comp (continuous_pi fun i => hb.cont.1.comp ((continuous_apply i).comp continuous_lastRow_adelic))
    exact ENNReal.measurable_ofReal.comp c2.measurable
  have m3 : Measurable fun g : G k n => ENNReal.ofReal (Real.exp (σ * lnd g)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ho.lnd.1)).measurable
  exact (m1.mul m2).mul m3

theorem translatedIntegrand_invariant (hn : 0 < n) (hp : ∀ x : Ad k, ‖psi x‖ = 1) (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (ho : OmApi k n)
    (φ : G k n → ℂ) (h2 : ∀ y g, IsUnipotentTrivialColumns₂ (0 + 1) y → co 1 0 φ (y * g) = psi (algebraMap k _ 1 * sup 0 y) * co 1 0 φ g)
    (τ : G k n) (hτ : ∀ y, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ 0 (τ * y * τ⁻¹)) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (σ : ℝ) :
    IsInvariantUnipotentTrivialColumns 0 (hh φ τ M F σ) := by
  intro y g hy
  unfold hh
  have e : τ * (y * g) = (τ * y * τ⁻¹) * (τ * g) := by group
  have z1 : IsUnipotentTrivialColumns₂ (0 + 1) (τ * y * τ⁻¹) := (hm.z0 _).2.2.1.1 ((hm.z0 _).2.1.2 (hτ y hy))
  have e1 : ∀ x : Ad k, ‖psi x‖ₑ = 1 := fun x => by rw [← ofReal_norm, hp, ENNReal.ofReal_one]
  rw [e, h2 _ _ z1, enorm_mul, e1, one_mul, lastRow_unipotent_mul₉ hn hm y g ((hm.z0 y).2.1.2 hy), ho.lnd.2.1, logNormDet_eq_zero_of_zeroPattern hl hm y hy, zero_add]

theorem step1 (hn : 0 < n) (hb : AdeleComponentProperties k) (hp : ∀ x : Ad k, ‖psi x‖ = 1) (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (ho : OmApi k n)
    (h1 : CoefficientOperatorProperties k n 1) (hmod : ∀ (f : G k n → ℝ≥0∞) t, Measurable f → IsInvariantUnipotentTrivialColumns 0 f → ∫⁻ g, f (dg t * g) ∂qm k n 0 =
      ENNReal.ofReal (Real.exp (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) * ∫⁻ g, f g ∂qm k n 0)
    (φ : AdelicBoundedContinuous k n) (h2 : ∀ y g, IsUnipotentTrivialColumns₂ (0 + 1) y → co 1 0 φ (y * g) = psi (algebraMap k _ 1 * sup 0 y) * co 1 0 φ g)
    (t : Fin n → (Ad k)ˣ) (ht : ∀ i, i.val + 1 = n → t i = 1) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (hF : Continuous F) (σ : ℝ) :
    ENNReal.ofReal (Real.exp (σ * lnd (dg t : G k n))) * UnfoldedWhittakerSquareIntegral φ (dg t) M F Set.univ σ =
      ENNReal.ofReal (Real.exp (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) * UnfoldedWhittakerSquareIntegral φ 1 M F Set.univ σ := by
  have h := hmod (hh φ 1 M F σ) t (measurable_translatedIntegrand hb ho h1 φ 1 M F hF σ)
    (translatedIntegrand_invariant hn hp hl hm ho φ h2 1 (fun y hy => by simpa using hy) M F σ)
  have e : ∀ g, hh φ 1 M F σ (dg t * g) = ENNReal.ofReal (Real.exp (σ * lnd (dg t : G k n))) * hh φ (dg t) M F σ g := by
    intro g
    have e1 : lastRow₄ (dg t * g) = lastRow₄ g := by
      funext i
      rw [lastRow_diagonal_mul hn, ht _ (by show n - 1 + 1 = n; omega), Units.val_one, one_mul]
    unfold hh
    rw [one_mul, e1, ho.lnd.2.1, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ring
  simp_rw [e] at h
  rw [lintegral_const_mul _ (measurable_translatedIntegrand hb ho h1 φ _ M F hF σ)] at h
  rw [integral_eq_lintegral_integrand, integral_eq_lintegral_integrand, Measure.restrict_univ]
  exact h

def TorusRuleFactor (Q : ℝ) (s : (Fin n → ℤ) → ℂ) (σ : ℝ) (l : Fin n → ℤ) : ℝ≥0∞ :=
  if 0 ≤ lastEntry l then ‖s l / (√Q : ℂ) ^ twoRhoPairing l‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (σ * (-((∑ j, l j : ℤ) : ℝ) * Real.log Q))) else 0

theorem cl_top (Q : ℝ) (s : (Fin n → ℤ) → ℂ) (σ : ℝ) (l : Fin n → ℤ) : TorusRuleFactor Q s σ l ≠ ⊤ := by
  unfold TorusRuleFactor
  split_ifs
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem rule_e (hb : AdeleComponentProperties k) (hm : MatApi (Ad k) n) (hc : AdelicGLComponentProperties k n) (hl : IdeleLogNormProperties k) (ho : OmApi k n) (hn : 0 < n) (v : Pl k)
    (hq : 1 < q v) (ϖ : (v.adicCompletion k)ˣ) (hU : Unif v ϖ) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ = 1) (F : (Fin n → EE k) → ℝ)
    (φ : G k n → ℂ) (τ : G k n) (s : (Fin n → ℤ) → ℂ) (σ : ℝ) (l : Fin n → ℤ) (g : G k n) (hK : gv v g ∈ KO v n)
    (hf : co 1 0 φ (τ * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co 1 0 φ (τ * g)) :
    hh φ τ M F σ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = TorusRuleFactor (q v) s σ l * hh φ τ M F σ g := by
  unfold hh TorusRuleFactor
  rw [← mul_assoc τ, hf, enorm_mul, wt_j hb hm hc hn v hq ϖ hU M hM F l g hK, ho.lnd.2.1,
    logNormDet_local_embedding hb hc hl v (by linarith) ϖ hU l, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  split_ifs
  · ring
  · simp

end GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
