import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.Poisson

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight logNorm_one₄)

theorem real_ineq (c E l Cv x Cd C1 a b C : ℝ) (hc : 0 ≤ c) (hE0 : 0 ≤ E) (hE : E ≤ 1) (hl : 0 ≤ l) (hCv : 0 ≤ Cv) (h1 : Cd ≤ C1)
    (h10 : 0 ≤ C1) (ha : a ≤ 0) (hb : b ≤ 0) (hC1 : C1 ≤ C) (hC2 : c * Cv * C1 * Real.exp (-C1 * b) ≤ C) :
    c * E * l * Cv * Real.exp (-x) * (Cd * Real.exp (x - Cd * (a + b))) ≤ C * l * Real.exp (-C * a) := by
  have s1 : Cd * Real.exp (x - Cd * (a + b)) ≤ C1 * Real.exp (x - C1 * (a + b)) :=
    calc _ ≤ C1 * Real.exp (x - Cd * (a + b)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ C1 * Real.exp (x - C1 * (a + b)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) h10
  have s2 : Real.exp (-x) * Real.exp (x - C1 * (a + b)) = Real.exp (-C1 * b) * Real.exp (-C1 * a) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have s3 : Real.exp (-C1 * a) ≤ Real.exp (-C * a) := Real.exp_le_exp.2 (by nlinarith)
  have p : 0 ≤ c * Cv * C1 * Real.exp (-C1 * b) := by positivity
  have hC0 : 0 ≤ C := h10.trans hC1
  calc _ ≤ c * E * l * Cv * Real.exp (-x) * (C1 * Real.exp (x - C1 * (a + b))) := mul_le_mul_of_nonneg_left s1 (by positivity)
    _ = E * l * (c * Cv * C1) * (Real.exp (-x) * Real.exp (x - C1 * (a + b))) := by ring
    _ = E * (l * (c * Cv * C1 * Real.exp (-C1 * b)) * Real.exp (-C1 * a)) := by rw [s2]; ring
    _ ≤ 1 * (l * C * Real.exp (-C * a)) := by gcongr
    _ = _ := by ring

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem norm_one_EE : ‖(1 : EE k)‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

theorem ideleLogNorm_nonpos_of_integral (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) (h1 : pinf a.val = 1) (h2 : IsIntegralAdele₂ a.val) : ln a ≤ 0 := by
  have := hl.le a 1 ⟨by rw [h1]; exact norm_one_EE, h2⟩
  simpa using this

variable [AdeleTopologyProperties k]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem L_int (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (g : G k m) :
    L (∫ x, v x) g = ∫ x, L (v x) g :=
  ((evL L g).integral_comp_comm (hv.integrable_of_hasCompactSupport hs)).symm

theorem ae_fin (hb : AdeleComponentProperties k) (N : ℕ) (M' : (Ad k)ˣ) (R : ℝ → ℝ)
    (h : ∀ x : ℝ, x ≤ 0 → ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ThetaMajorantSum N M' g ∂qm k m m ≤ ENNReal.ofReal (R x)) :
    ∀ᵐ g ∂(qm k m m).restrict {g | lnd g < 0}, ThetaMajorantSum N M' g ≠ ⊤ := by
  have sub : {g : G k m | lnd g < 0} ⊆ ⋃ j : ℕ, {g | lnd g ∈ Set.Icc (-(j : ℝ) - 1) (-(j : ℝ) - 1 + 1)} := by
    intro g hg
    have hg' : (0 : ℝ) ≤ -lnd g := by have : lnd g < 0 := hg; linarith
    refine Set.mem_iUnion.2 ⟨⌊-lnd g⌋₊, ?_, ?_⟩
    · have := Nat.lt_floor_add_one (-lnd g); linarith
    · have := Nat.floor_le hg'; linarith
  refine ae_restrict_of_ae_restrict_of_subset sub ((ae_restrict_iUnion_iff _ _).2 fun j => ?_)
  have := ae_lt_top (measurable_gaugeSum hb N M') (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (h (-(j : ℝ) - 1) (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)))
  exact this.mono fun g hg => hg.ne

theorem int_bd (hb : AdeleComponentProperties k) (hlm : Measurable (lnd : G k m → ℝ)) (M M' : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V)
    (N : ℕ) (K1 : ℝ) (hK : 0 ≤ K1) (h : ∀ g ξ, ‖T M L v g ξ‖ ≤ K1 * ∏ i, gz N M' ((g.inv *ᵥ ra ξ) i)) (x R : ℝ)
    (hd : ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ThetaMajorantSum N M' g ∂qm k m m ≤ ENNReal.ofReal R) :
    ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ)‖ₑ ∂qm k m m ≤
      ENNReal.ofReal (K1 * Real.exp (-x) * R) := by
  have ms : MeasurableSet {g : G k m | lnd g ∈ Set.Icc x (x + 1)} := hlm measurableSet_Icc
  calc _ ≤ ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ENNReal.ofReal (K1 * Real.exp (-x)) * ThetaMajorantSum N M' g ∂qm k m m := by
        refine setLIntegral_mono' ms fun g hg => ?_
        rw [enorm_mul, ENNReal.ofReal_mul hK, mul_right_comm]
        refine mul_le_mul' (Ps_le M M' L v N K1 hK h g) ?_
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by have := hg.1; linarith))
    _ = ENNReal.ofReal (K1 * Real.exp (-x)) * ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ThetaMajorantSum N M' g ∂qm k m m :=
        lintegral_const_mul _ (measurable_gaugeSum hb N M')
    _ ≤ ENNReal.ofReal (K1 * Real.exp (-x)) * ENNReal.ofReal R := mul_le_mul' le_rfl hd
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

end GeneralLinearForms.Proofs₂.ContinuationEqualRank
