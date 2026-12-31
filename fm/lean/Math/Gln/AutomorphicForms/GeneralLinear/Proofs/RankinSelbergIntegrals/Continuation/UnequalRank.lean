import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationUnequalRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

theorem main : ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_int → UnfoldingAlongTower → MellinIntegralSlabBound → St_con3 := by
  intro hom hint hupc hmel k _ _ _ m hm
  obtain ⟨N, hN⟩ := hint k m m hm le_rfl
  obtain ⟨B, hB0, hB⟩ := hN 1
  have hGa : Ga m N (1 : (Ad k)ˣ) 1 (fun _ : G k m => (1 : ℂ)) := by
    intro y t o _ _
    rw [Finset.prod_eq_one]
    · simp
    · intro i hi
      simp only [Finset.mem_filter] at hi
      omega
  have hvol : ∀ x : ℝ, qm k m m {g | lnd g ∈ Set.Icc x (x + 1)} ≤ ENNReal.ofReal B := by
    intro x
    simpa using hB 1 x (fun _ => 1) (fun _ _ _ => rfl) hGa
  have hlc : Continuous (lnd : G k m → ℝ) := (hom k m).lnd.1
  refine ⟨B, fun A Θ κ K s₀ hT hG hR hΘ _ hK hb => ?_⟩
  let F : G k m → ℂ := fun g => Θ g * ((Real.exp (-κ * lnd g) : ℝ) : ℂ)
  have hFm : Measurable F :=
    hΘ.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hlc))).measurable
  have hF : ∀ g, lnd g ≤ 0 → ‖F g‖ ≤ K := by
    intro g hg
    show ‖Θ g * ((Real.exp (-κ * lnd g) : ℝ) : ℂ)‖ ≤ K
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc ‖Θ g‖ * Real.exp (-κ * lnd g) ≤ K * Real.exp (κ * lnd g) * Real.exp (-κ * lnd g) :=
          mul_le_mul_of_nonneg_right (hb g hg) (Real.exp_pos _).le
      _ = K := by rw [mul_assoc, ← Real.exp_add]; simp
  have hS : ∀ x : ℝ, MeasurableSet {g : G k m | lnd g ∈ Set.Icc x (x + 1)} :=
    fun x => hlc.measurable measurableSet_Icc
  obtain ⟨hd, hn⟩ := hmel (G k m) (qm k m m) F lnd (B * K) hFm.aestronglyMeasurable hlc.measurable
    (mul_nonneg hB0 hK) (by
      intro x hx
      calc ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂qm k m m
          ≤ ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ENNReal.ofReal K ∂qm k m m := by
            refine setLIntegral_mono' (hS x) fun g hg => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hF g (hg.2.trans hx))
        _ = ENNReal.ofReal K * qm k m m {g | lnd g ∈ Set.Icc x (x + 1)} := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := by gcongr; exact hvol x
        _ = ENNReal.ofReal (B * K) := by rw [← ENNReal.ofReal_mul hK, mul_comm])
  refine ⟨fun s => ∫ g in {g | lnd g < 0}, F g * exp (s * lnd g) ∂qm k m m, hd,
    fun s hs => (hn s hs).2, by simpa using mul_nonneg hB0 hK, fun s hs => ?_⟩
  rw [zero_div, add_zero, hupc k m A Θ (s - κ) hm hT hG hR (by simp; linarith)]
  congr 1; funext g
  show Θ g * exp ((s - κ) * lnd g) = Θ g * ((Real.exp (-κ * lnd g) : ℝ) : ℂ) * exp (s * lnd g)
  rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

end GeneralLinearForms.Proofs₂.ContinuationUnequalRank
