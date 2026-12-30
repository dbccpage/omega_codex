import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingAlongTowerProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem enorm_exp_mul_ofReal (s : ℂ) (y : ℝ) : ‖Complex.exp (s * y)‖ₑ = ENNReal.ofReal (Real.exp (s.re * y)) := by
  rw [← ofReal_norm, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

theorem integ (hom : ReductionTheory.ReductionTheoryDef3) (hint : ReductionTheory.St_int) (hint0 : ReductionTheory.St_int0) (hmel : MellinIntegralSlabBound) (A : ℕ → G k m → ℂ) (s : ℂ)
    (hT : Tow A) (hG : HasAllGauges A) (hs : (m : ℝ) < s.re) (p : ℕ) (hp : p < m) :
    IntegrableOn (fun g => A p g * Complex.exp (s * lnd g)) {g | lnd g < 0} (qm k m p) := by
  have hlc : Continuous (lnd : G k m → ℝ) := (hom k m).lnd.1
  have hlm : Measurable (lnd : G k m → ℝ) := hlc.measurable
  have hcm : Measurable fun g : G k m => Complex.exp (s * lnd g) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc))).measurable
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · obtain ⟨N, hN⟩ := hint0 k m s.re hs
    obtain ⟨M, K0, hga⟩ := hG 0 hp N
    obtain ⟨B, -, hB⟩ := hN M
    have hb := hB K0 (A 0) hga (fun γ g hγ => congrArg norm (hT.invq 0 hp γ g hγ))
    refine ⟨((hT.meas 0 hp).mul hcm).aestronglyMeasurable, ?_⟩
    show ∫⁻ g in {g | lnd g < 0}, ‖A 0 g * Complex.exp (s * lnd g)‖ₑ ∂qm k m 0 < ⊤
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B * K0))
    refine le_trans (setLIntegral_le_lintegral _ _) (Eq.trans_le ?_ hb)
    congr 1
    funext g
    rw [enorm_mul, enorm_exp_mul_ofReal]
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (m : ℝ) - p := ⟨_, rfl⟩
    have hpm : (p : ℝ) < m := by exact_mod_cast hp
    have hc0 : 0 ≤ c := by rw [hc]; linarith
    obtain ⟨N, hN⟩ := hint k m p hp0 hp.le
    obtain ⟨M, K0, hga⟩ := hG p hp N
    obtain ⟨B, -, hB⟩ := hN M
    obtain ⟨F, hF⟩ : ∃ F : G k m → ℂ, F = fun g => A p g * Complex.exp ((c * lnd g : ℝ) : ℂ) := ⟨_, rfl⟩
    have hFm : Measurable F := by
      rw [hF]
      exact (hT.meas p hp).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_const.mul hlc))).measurable
    have hsl : ∀ x : ℝ, x + 1 ≤ 0 → ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂qm k m p ≤
        ENNReal.ofReal (max 0 (B * K0 * Real.exp c)) := by
      intro x _
      have hb := hB K0 x (A p) (hT.invq p hp) hga
      rw [← hc] at hb
      have e1 : Real.exp (c * (x + 1)) * Real.exp (-c * x) = Real.exp c := by
        rw [← Real.exp_add]; congr 1; ring
      calc ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂qm k m p
          ≤ ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ENNReal.ofReal (Real.exp (c * (x + 1))) * ‖A p g‖ₑ ∂qm k m p := by
            refine setLIntegral_mono' (hlm measurableSet_Icc) fun g hg => ?_
            rw [hF, enorm_mul, ← ofReal_norm (Complex.exp _), Complex.norm_exp_ofReal, mul_comm]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hg.2 hc0))) le_rfl
        _ = ENNReal.ofReal (Real.exp (c * (x + 1))) * ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖A p g‖ₑ ∂qm k m p :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (c * (x + 1))) * ENNReal.ofReal (B * K0 * Real.exp (-c * x)) :=
            mul_le_mul' le_rfl hb
        _ = ENNReal.ofReal (B * K0 * Real.exp c) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← e1]; congr 1; ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hsr : 0 < (s - c).re := by
      rw [Complex.sub_re, Complex.ofReal_re, hc]
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      linarith
    have hI := ((hmel (G k m) (qm k m p) F lnd _ hFm.aestronglyMeasurable hlm (le_max_left _ _) hsl).2 (s - c) hsr).1
    refine hI.congr_fun (fun g _ => ?_) (measurableSet_lt hlm measurable_const)
    rw [hF]
    show A p g * Complex.exp ((c * lnd g : ℝ) : ℂ) * Complex.exp ((s - c) * lnd g) = A p g * Complex.exp (s * lnd g)
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem main : ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_unf → ReductionTheory.St_int → ReductionTheory.St_int0 → MirabolicExpansion.St_chain → MellinIntegralSlabBound → UnfoldingAlongTower := by
  intro hom hunf hint hint0 hch hmel k _ _ _ m A Θ s hm hT hG hR hs
  have hlc : Continuous (lnd : G k m → ℝ) := (hom k m).lnd.1
  have hlm : Measurable (lnd : G k m → ℝ) := hlc.measurable
  have hE : MeasurableSet {g : G k m | lnd g < 0} := measurableSet_lt hlm measurable_const
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℂ, ρ = fun x : ℝ => if x < 0 then Complex.exp (s * x) else 0 := ⟨_, rfl⟩
  have hρm : Measurable ρ := by
    rw [hρ]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable measurable_const
  have ind : ∀ F : G k m → ℂ, (fun g => F g * ρ (lnd g)) =
      Set.indicator {g | lnd g < 0} (fun g => F g * Complex.exp (s * lnd g)) := by
    intro F; funext g; simp only [hρ, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> simp
  have e1 : ∀ (μ : Measure (G k m)) (F : G k m → ℂ),
      ∫ g in {g | lnd g < 0}, F g * Complex.exp (s * lnd g) ∂μ = ∫ g, F g * ρ (lnd g) ∂μ := by
    intro μ F; rw [← integral_indicator hE, ind F]
  have hI : ∀ p < m, Integrable (fun g => A p g * ρ (lnd g)) (qm k m p) := fun p hp => by
    rw [ind]; exact (integrable_indicator_iff hE).2 (integ hom hint hint0 hmel A s hT hG hs p hp)
  have hlr : ∀ (γ : GL (Fin m) k) (g : G k m), lnd (rat γ * g) = lnd g := fun γ g => by
    rw [(hom k m).lnd.2.1, (hom k m).lnd.2.2, zero_add]
  have hm1 : m - 1 < m := by omega
  have hBq : IsInvariantRationalUnipotentFromRow (m - 1) (fun g => A (m - 1) g * ρ (lnd g)) := fun γ g hγ => by
    show A (m - 1) (rat γ * g) * ρ (lnd (rat γ * g)) = A (m - 1) g * ρ (lnd g)
    rw [hT.invq (m - 1) hm1 γ g hγ, hlr]
  have hRel : Rel m le_rfl (fun g => Θ g * ρ (lnd g)) (fun g => A (m - 1) g * ρ (lnd g)) := by
    intro g hsum
    simp only [hlr] at hsum ⊢
    by_cases h0 : ρ (lnd g) = 0
    · simp only [h0, mul_zero]; exact hasSum_zero
    · have hsum' : Summable fun ξ : NonzeroVector k m => ‖A (m - 1) (rat (up le_rfl (rep ξ.1)) * g)‖ := by
        refine (hsum.mul_right ‖ρ (lnd g)‖⁻¹).congr fun ξ => ?_
        rw [norm_mul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), mul_one]
      exact (hR g hsum').mul_right _
  have key := (hunf k m m le_rfl hm).2 (fun g => Θ g * ρ (lnd g)) (fun g => A (m - 1) g * ρ (lnd g)) ((hT.meas (m - 1) hm1).mul (hρm.comp hlm)) hBq (hI (m - 1) hm1) hRel
  have hc := hch k m A ρ hT hρm hI
  rw [e1, e1, key.2, hc]

end GeneralLinearForms.Proofs₂.UnfoldingAlongTowerProof
