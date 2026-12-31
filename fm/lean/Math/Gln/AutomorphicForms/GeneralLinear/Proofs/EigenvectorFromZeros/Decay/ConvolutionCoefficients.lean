import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.ModerateGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DecayConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le lint intg)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

variable [AdeleTopologyProperties k]

theorem step_archConvolution_comm (hc : St_cmp) (hp : St_psi) (hbx : St_box) (ha : St_avg) (ht : St_ht)
    (ν : Measure (GL (Fin (m + 1)) (EE k))) [SigmaFinite ν] (c : k) (p : ℕ) {r : ℕ}
    {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ)
    (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) {F : G k (m + 1) → ℂ}
    (h : HasModerateGrowthOfOrder r F) : step c p (cvE ν κ F) = cvE ν κ (step c p F) := by
  obtain ⟨hF, C, hb⟩ := h
  funext g
  obtain ⟨K, hK⟩ := GeneralLinearForms.Proofs₂.HolomorphicFourierStep.hcol (k := k) (n := m + 1) hbx ht p
  have A := ha k (Fin p)
  have := A.prob
  have hmem : ∀ᵐ x ∂((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)), x ∈ (Set.univ.pi fun _ : Fin p => D0 k) :=
    ae_restrict_mem₀ A.dom.nullMeasurableSet
  have : SecondCountableTopology (Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k)) :=
    inferInstanceAs (SecondCountableTopology (_ → _ → _))
  have : SecondCountableTopology (GL (Fin (m + 1)) (EE k)) := sc_units _
  let f : (Fin p → Ad k) → GL (Fin (m + 1)) (EE k) → ℂ := fun x t =>
    F (RankinSelbergDefinitions.col p x * g * jE t) * κ t * conj (psi (algebraMap k _ c * lastEntry x))
  have cF : Continuous fun q : (Fin p → Ad k) × GL (Fin (m + 1)) (EE k) => F (RankinSelbergDefinitions.col p q.1 * g * jE q.2) :=
    hF.comp ((((GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.cont_col p).comp continuous_fst).mul continuous_const).mul
      ((hc k (m + 1)).cont.2.1.comp continuous_snd))
  have mf : Measurable (Function.uncurry f) :=
    (cF.measurable.mul (hκ.comp measurable_snd)).mul
      ((GeneralLinearForms.Proofs₂.HolomorphicFourierStep.cont_chi hp c p).measurable.comp measurable_fst)
  have hg0 := ((ht k (m + 1)).one g).1
  have hi : Integrable (Function.uncurry f) (((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)).prod ν) := by
    refine ⟨mf.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ mf.enorm.aemeasurable]
    have b1 : ∀ x ∈ (Set.univ.pi fun _ : Fin p => D0 k), ∫⁻ t, ‖Function.uncurry f (x, t)‖ₑ ∂ν ≤
        ENNReal.ofReal (|C| * (2 * (K * hh g)) ^ r) * ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν := by
      intro x hx
      have e : ∀ t, ‖Function.uncurry f (x, t)‖ₑ = ‖F (RankinSelbergDefinitions.col p x * g * jE t) * κ t‖ₑ := fun t => by
        show ‖F (RankinSelbergDefinitions.col p x * g * jE t) * κ t * conj (psi (algebraMap k _ c * lastEntry x))‖ₑ = _
        rw [enorm_mul _ (conj _), ← ofReal_norm (conj _), RCLike.norm_conj, (hp k).2.1, ENNReal.ofReal_one, mul_one]
      simp_rw [e]
      refine (lint ht ν hb (RankinSelbergDefinitions.col p x * g) κ).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have h0 := ((ht k (m + 1)).one (RankinSelbergDefinitions.col p x * g)).1
      have h1 := (((ht k (m + 1)).one (RankinSelbergDefinitions.col p x)).2.2.2 g).trans
        (mul_le_mul_of_nonneg_right (hK x hx) (le_trans zero_le_one hg0))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) r) (abs_nonneg C)
    refine lt_of_le_of_lt (lintegral_mono_ae (hmem.mono fun x hx => b1 x hx)) ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  calc step c p (cvE ν κ F) g
      = ∫ x, ∫ t, f x t ∂ν ∂((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)) := by
        unfold step avg cvE
        exact integral_congr_ae (Eventually.of_forall fun x => (integral_mul_const _ _).symm)
    _ = ∫ t, ∫ x, f x t ∂((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)) ∂ν := integral_integral_swap hi
    _ = cvE ν κ (step c p F) g := by
        unfold cvE step avg
        congr 1; funext t
        rw [← integral_mul_const]
        congr 1; funext x
        simp only [f]
        rw [mul_assoc (RankinSelbergDefinitions.col p x)]; ring

theorem coefficient_archConvolution_comm (hc : St_cmp) (hp : St_psi) (hbx : St_box) (ha : St_avg) (ht : St_ht)
    (ν : Measure (GL (Fin (m + 1)) (EE k))) [SigmaFinite ν] (c : k) {r : ℕ}
    {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ)
    (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) {F : G k (m + 1) → ℂ}
    (h : HasModerateGrowthOfOrder r F) (j : ℕ) : HasModerateGrowthOfOrder r (coF c F j) ∧ coF c (cvE ν κ F) j = cvE ν κ (coF c F j) := by
  induction j with
  | zero => exact ⟨h, rfl⟩
  | succ j ih =>
    refine ⟨moderateGrowth_step hp hbx ha ht c _ ih.1, ?_⟩
    show step c _ (coF c (cvE ν κ F) j) = _
    rw [ih.2, step_archConvolution_comm hc hp hbx ha ht ν c _ hκ hfin ih.1]
    rfl

end GeneralLinearForms.Proofs₂.DecayConvolution
