import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorisationAtPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.EulerProductOnePlace GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem invq (hm : St_mat) {α : Type} {Ψ : G k m → α} (h : IsInvariantUnipotentTrivialColumns 0 Ψ) : IsInvariantRationalUnipotentFromRow 0 Ψ := fun γ g hγ =>
  h _ g ((((hm k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.2 0 (((hm k m).z0 γ).2.1.1 (((hm k m).z0 γ).1.2 hγ)))

theorem rtC (htr : St_trans) (hr : St_right) {Ψ : G k m → ℂ} (mΨ : Measurable Ψ) (iΨ : IsInvariantRationalUnipotentFromRow 0 Ψ) (y : G k m) :
    (Integrable (fun g => Ψ (g * y)) (qm k m 0) ↔ Integrable Ψ (qm k m 0)) ∧ ∫ g, Ψ (g * y) ∂qm k m 0 = ∫ g, Ψ g ∂qm k m 0 := by
  have := htr (G k m) (G k m) (qm k m 0) (qm k m 0) (fun g => Ψ (g * y)) Ψ 1 one_pos (mΨ.comp (measurable_mul_const y)) mΨ fun h mh _ => by
    rw [ENNReal.ofReal_one, one_mul]
    exact (hr k m 0 (fun g => h (Ψ g)) (mh.comp mΨ) (fun γ g hγ => congrArg h (iΨ γ g hγ))).1 y
  simpa using this

def fb (u : Pl k) (f : GL (Fin m) (u.adicCompletion k) → ℂ) (g : GL (Fin m) (u.adicCompletion k)) : ℂ := mK u fun κ => f (g * κ)

theorem integral_eq_integral_compactAverage (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (ho : OmApi k m) (hm : St_mat) (hq : ReductionTheoryDef4) (htr : St_trans) (hr : St_right) (u : Pl k)
    {f : GL (Fin m) (u.adicCompletion k) → ℂ} (hf : SmN u f) {F₁ : G k m → ℂ} (m1 : Measurable F₁) (z1 : IsInvariantUnipotentTrivialColumns 0 F₁) (r1 : ∀ x h, F₁ (h * finitePlaceEmbedding u x) = F₁ h)
    (hi : Integrable (fun h => f (gv u h) * F₁ h) (qm k m 0)) :
    Integrable (fun h => fb u f (gv u h) * F₁ h) (qm k m 0) ∧ ∫ h, f (gv u h) * F₁ h ∂qm k m 0 = ∫ h, fb u f (gv u h) * F₁ h ∂qm k m 0 := by
  have cφ := lc hb hc u hf
  have := (hq k m 0).2.1
  have fin : IsFiniteMeasure ((Measure.haar : Measure (G k m)).restrict (B0 k m)) := ⟨by rw [Measure.restrict_apply_univ]; exact B0_fin ho hc⟩
  set V : ℝ := ((Measure.haar : Measure (G k m)) (B0 k m)).toReal with hV
  have V0 : V ≠ 0 := (ENNReal.toReal_pos (B0_pos hc).ne' (B0_fin ho hc).ne).ne'
  have mF : Measurable fun h : G k m => f (gv u h) * F₁ h := cφ.measurable.mul m1
  have zF : IsInvariantUnipotentTrivialColumns 0 fun h : G k m => f (gv u h) * F₁ h := fun y g hy => by
    show f (gv u (y * g)) * F₁ (y * g) = _
    rw [map_mul, hf.1 (gv u y) _ ((((hm (Ad k) m).map _ (pv u)).2.2.2 y).2.2.2 0 hy).1, z1 y g hy]
  have tr : ∀ y h : G k m, f (gv u (h * y)) * F₁ h = (fun h => f (gv u h) * F₁ h) (h * finitePlaceEmbedding u (gv u y)) := fun y h => by
    show _ = f (gv u (h * finitePlaceEmbedding u (gv u y))) * F₁ (h * finitePlaceEmbedding u (gv u y))
    rw [r1, map_mul, map_mul, (hc.jF u _).2.1]
  have mK' : Measurable (Function.uncurry fun (y h : G k m) => f (gv u (h * y)) * F₁ h) :=
    (cφ.measurable.comp (measurable_snd.mul measurable_fst)).mul (m1.comp measurable_snd)
  have I : Integrable (Function.uncurry fun (y h : G k m) => f (gv u (h * y)) * F₁ h) (((Measure.haar : Measure (G k m)).restrict (B0 k m)).prod (qm k m 0)) := by
    refine ⟨mK'.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ mK'.enorm.aemeasurable]
    have : ∀ y : G k m, ∫⁻ h, ‖Function.uncurry (fun (y h : G k m) => f (gv u (h * y)) * F₁ h) (y, h)‖ₑ ∂qm k m 0 = ∫⁻ h, ‖f (gv u h) * F₁ h‖ₑ ∂qm k m 0 := fun y => by
      simp only [Function.uncurry_apply_pair, tr]
      exact (hr k m 0 (fun h => ‖f (gv u h) * F₁ h‖ₑ) mF.enorm (fun γ g hγ => congrArg _ (invq hm zF γ g hγ))).1 _
    simp only [this, lintegral_const]
    exact ENNReal.mul_lt_top hi.2 (measure_lt_top _ _)
  have sw := integral_integral_swap I
  have e1 : ∀ y : G k m, ∫ h, f (gv u (h * y)) * F₁ h ∂qm k m 0 = ∫ h, f (gv u h) * F₁ h ∂qm k m 0 := fun y => by
    simp only [tr]
    exact (rtC htr hr mF (invq hm zF) _).2
  have e2 : ∀ h : G k m, ∫ y in B0 k m, f (gv u (h * y)) * F₁ h ∂Measure.haar = V * (fb u f (gv u h) * F₁ h) := fun h => by
    rw [integral_mul_const, fb, mK]
    simp only [map_mul]
    rw [← hV]
    have V0' : (V : ℂ) ≠ 0 := by exact_mod_cast V0
    field_simp
  simp only [e1, e2, integral_const, integral_const_mul] at sw
  have I2 := I.integral_prod_right
  simp only [Function.uncurry_apply_pair, e2] at I2
  refine ⟨by simpa [V0] using I2.const_mul (V : ℂ)⁻¹, ?_⟩
  rw [Measure.real, Measure.restrict_apply_univ, ← hV, Complex.real_smul] at sw
  exact mul_left_cancel₀ (by exact_mod_cast V0) sw

end GeneralLinearForms.Proofs₂.FactorisationAtPlaces
