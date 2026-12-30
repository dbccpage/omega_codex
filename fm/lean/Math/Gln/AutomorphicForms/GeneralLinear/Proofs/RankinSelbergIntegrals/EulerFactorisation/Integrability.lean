import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Holomorphy.ExponentialIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorisationIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem rationalInvariant_of_unipotentInvariant (hmat : St_mat) {m : ℕ} (f : G k m → ℝ) (hf : IsInvariantUnipotentTrivialColumns 0 f) : IsInvariantRationalUnipotentFromRow 0 f := by
  intro γ g hγ
  have hz : IsUnipotentTrivialColumns₂ 0 γ := ((hmat k m).z0 γ).2.1.mp (((hmat k m).z0 γ).1.mpr hγ)
  exact hf _ g ((((hmat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.2 0 hz)

theorem pt_bound {x y : ℂ} {Kb : ℝ} (hy : ‖y‖ ≤ Kb) (w : ℂ) (l σ : ℝ) (hw : w.re * l ≤ σ * l) :
    ‖x * y * exp (w * l)‖ₑ ≤ ENNReal.ofReal Kb * (‖x‖ₑ * ENNReal.ofReal (Real.exp (σ * l))) := by
  have hK : 0 ≤ Kb := (norm_nonneg _).trans hy
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have : (w * (l : ℂ)).re = w.re * l := by simp
  rw [this]
  have h1 := Real.exp_le_exp.mpr hw
  have h2 : 0 ≤ Real.exp (w.re * l) := (Real.exp_pos _).le
  calc ‖x‖ * ‖y‖ * Real.exp (w.re * l) ≤ ‖x‖ * Kb * Real.exp (σ * l) := by gcongr
    _ = Kb * (‖x‖ * Real.exp (σ * l)) := by ring

theorem pt_bound2 {x y : ℂ} {Kb : ℝ} (hy : ‖y‖ ≤ Kb) (l τ σ : ℝ) (hw : τ * l ≤ σ * l) :
    ‖x * y‖ₑ * ENNReal.ofReal (Real.exp (τ * l)) ≤ ENNReal.ofReal Kb * (‖x‖ₑ * ENNReal.ofReal (Real.exp (σ * l))) := by
  have hK : 0 ≤ Kb := (norm_nonneg _).trans hy
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg (x * y)), ← ENNReal.ofReal_mul (norm_nonneg x),
    ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul]
  have h1 := Real.exp_le_exp.mpr hw
  calc ‖x‖ * ‖y‖ * Real.exp (τ * l) ≤ ‖x‖ * Kb * Real.exp (σ * l) := by gcongr
    _ = Kb * (‖x‖ * Real.exp (σ * l)) := by ring

variable [AdeleTopologyProperties k]

theorem main : ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_int0 → GeneralLinearForms.RankinSelbergIntegrals.MellinIntegralSlabBound → GeneralLinearForms.RankinSelbergIntegrals.GaugeBoundedProductIntegral := by
  intro hmat hom hint0 _ k _ _ _ m κ R M₀ K Kb hm hκ
  have hlm : Measurable (lnd : G k m → ℝ) := (hom k m).lnd.1.measurable
  set σ' : ℝ := m + |R| + κ + 1
  have hσ' : (m : ℝ) < σ' := by have := abs_nonneg R; simp only [σ']; linarith
  obtain ⟨N', hN'⟩ := hint0 k m σ' hσ'
  obtain ⟨B, hB0, hB⟩ := hN' M₀
  refine ⟨max 0 (Kb * (B * K N')), fun a b ha hb hab haZ => ?_⟩
  have hQ : IsInvariantRationalUnipotentFromRow 0 (fun g => ‖a g‖) := rationalInvariant_of_unipotentInvariant hmat _ haZ
  have hexpm : ∀ w : ℂ, Measurable fun g : G k m => exp (w * lnd g) := fun w =>
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp hlm))
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hint0 k m (s.re - κ) (by linarith)
    obtain ⟨B1, -, hB1⟩ := hN M₀
    have hfin := hB1 (K N) a (ha N) hQ
    refine ⟨(hab.mul (hexpm _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono fun g => pt_bound (hb g) (s - κ) (lnd g) (s.re - κ) (le_of_eq (by simp))) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hfin ENNReal.ofReal_lt_top)
  · set A : Set (G k m) := {g | 0 ≤ lnd g}
    have hA : MeasurableSet A := measurableSet_le measurable_const hlm
    have hfin : ∫⁻ g, ‖a g * b g‖ₑ * ENNReal.ofReal (Real.exp ((R + κ + 1) * |lnd g|)) ∂(qm k m 0).restrict A ≤
        ENNReal.ofReal Kb * ENNReal.ofReal (B * K N') := by
      calc _ ≤ ∫⁻ g in A, ENNReal.ofReal Kb * (‖a g‖ₑ * ENNReal.ofReal (Real.exp (σ' * lnd g))) ∂qm k m 0 := by
            refine setLIntegral_mono' hA fun g hg => ?_
            have hg' : (0 : ℝ) ≤ lnd g := hg
            rw [abs_of_nonneg hg']
            refine pt_bound2 (hb g) (lnd g) _ σ' (mul_le_mul_of_nonneg_right ?_ hg')
            simp only [σ']; have := le_abs_self R; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
        _ ≤ ∫⁻ g, ENNReal.ofReal Kb * (‖a g‖ₑ * ENNReal.ofReal (Real.exp (σ' * lnd g))) ∂qm k m 0 :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal Kb * ∫⁻ g, ‖a g‖ₑ * ENNReal.ofReal (Real.exp (σ' * lnd g)) ∂qm k m 0 :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr; exact hB (K N') a (ha N') hQ
    have hfin' := lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    obtain ⟨hd, hbd⟩ := GeneralLinearForms.Proofs₂.L_b78.hol ((qm k m 0).restrict A) (fun g => a g * b g) lnd (R + κ)
      hab.aestronglyMeasurable hlm hfin'
    have hin : ∀ s : ℂ, ‖s‖ < R → |(s - κ).re| < R + κ := by
      intro s hs
      have : (s - κ).re = s.re - κ := by simp
      rw [this]
      have := Complex.abs_re_le_norm s
      rw [abs_lt]; constructor <;> [skip; skip] <;> linarith [abs_le.mp this |>.1, abs_le.mp this |>.2]
    refine ⟨?_, fun s hs => ?_⟩
    · have hc : DifferentiableOn ℂ (fun s : ℂ => s - κ) {s | ‖s‖ < R} := (differentiable_id.sub_const _).differentiableOn
      exact hd.comp hc fun s hs => hin s hs
    · refine ((hbd (s - κ) (hin s hs).le).2).trans ?_
      refine ENNReal.toReal_le_of_le_ofReal (le_max_left _ _) (hfin.trans ?_)
      rw [← ENNReal.ofReal_mul ((norm_nonneg _).trans (hb 1))]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

end GeneralLinearForms.Proofs₂.EulerFactorisationIntegrability
