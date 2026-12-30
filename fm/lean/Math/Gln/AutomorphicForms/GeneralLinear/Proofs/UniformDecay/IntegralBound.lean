import Gln.AutomorphicForms.GeneralLinear.Proofs.UniformDecay.GrowthBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformDecayContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.UniformDecay
open GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem term_dec (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hp : St_psi) (hmA : MatApi (Ad k) m)
    (hlm : ∀ g h : G k m, lnd (g * h) = lnd g + lnd h) {c : ℝ} (hc0 : 0 ≤ c) (hc : FtC k m c) (D M : (Ad k)ˣ)
    (hD : IsDif D) (hM : pinf M.val = 1) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v)
    (hs : HasCompactSupport v) (u₀ : ℝ) (hL2 : ∀ x y g, L (v x) (blockScalarDiagonal m (zr k y) * g) = exp (-(m * u₀ * y) * I) * L (v x) g)
    (hDk : UniformRapidDecay (fun x => (L (v x) : G k m → ℂ))) (hdec : ∀ N : ℕ, ∃ C, ∀ u, ‖vh v u‖ * (1 + ‖u‖) ^ N ≤ C) (N Nd : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (g : G k m) (ξ : Fin m → k), ξ ≠ 0 →
      ‖T M L v g ξ‖ ≤ K * Real.exp (N * lnd g) * ∏ i, gz Nd (M * D⁻¹) ((g.inv *ᵥ ra ξ) i) := by
  obtain ⟨N₀, hN, hN0⟩ := hb.den ((M * D⁻¹)⁻¹).val
  obtain ⟨C2, hC2⟩ := hDk (2 * N)
  obtain ⟨Cp, hCp⟩ := hdec (2 * (Nd * m) + 2 * N * m * Module.finrank ℚ k)
  have Cp0 : 0 ≤ Cp := le_trans (by positivity) (hCp 0)
  set R := 2 * N * m * Module.finrank ℚ k with hR
  set A := ‖L‖ * Cp with hA
  set B := volume.real (tsupport v) * max C2 0 * (N₀ : ℝ) ^ R with hB
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := mul_nonneg (mul_nonneg measureReal_nonneg (le_max_right _ _)) (by positivity)
  refine ⟨c * Real.exp (m * ln M) * Real.sqrt (A * B), by positivity, fun g ξ hξ => ?_⟩
  have P0 : 0 ≤ ∏ i, gz Nd (M * D⁻¹) ((g.inv *ᵥ ra ξ) i) := Finset.prod_nonneg fun i _ => decayWeight_nonneg₃ _ _ _
  rw [T_eq hb hc D M hD hM L v hv hs]
  split_ifs with h
  · set uu := pinf ∘ (g.inv *ᵥ ra ξ) with huu
    have hz : ∀ i, IsIntegralAdele₂ ((N₀ : Ad k) * (g.inv *ᵥ ra ξ) i) := fun i => by
      have : (N₀ : Ad k) * (g.inv *ᵥ ra ξ) i = ((N₀ : Ad k) * ((M * D⁻¹)⁻¹).val) * ((M * D⁻¹).val * (g.inv *ᵥ ra ξ) i) := by
        rw [mul_assoc, ← mul_assoc ((M * D⁻¹)⁻¹).val, Units.inv_mul, one_mul]
      rw [this]; exact isIntegralAdele_mul hN0 (h i)
    have X0 : 0 ≤ ‖L (vh v uu) g‖ := norm_nonneg _
    have h1 : ‖L (vh v uu) g‖ ≤ A / (1 + ‖uu‖) ^ (2 * (Nd * m) + R) := by
      have a0 : 0 < (1 + ‖uu‖) ^ (2 * (Nd * m) + R) := by positivity
      refine (((L (vh v uu)).norm_coe_le_norm g).trans (L.le_opNorm _)).trans ?_
      rw [le_div_iff₀ a0, hA, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCp uu) (norm_nonneg _)
    have h2 := bd2 hb hl hmA hlm L v hv hs u₀ hL2 N C2 (fun x g hg => hC2 x g hg) N₀ hN g ξ hξ hz
    have h3 := geo _ A B _ (1 + ‖uu‖) (Nd * m) R X0 A0 B0 (Real.exp_pos _).le (by linarith [norm_nonneg uu]) h1 h2
    have h4 := inv_pow_le_prod_gauge Nd (M * D⁻¹) _ h
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc0, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc c * Real.exp (m * ln M) * ‖L (vh v uu) g‖ ≤
          c * Real.exp (m * ln M) * (Real.sqrt (A * B) * Real.exp (N * lnd g) / (1 + ‖uu‖) ^ (Nd * m)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = c * Real.exp (m * ln M) * Real.sqrt (A * B) * Real.exp (N * lnd g) * ((1 + ‖uu‖) ^ (Nd * m))⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  · rw [norm_zero]; positivity

theorem Ps_dec (M M' : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (N Nd : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (g : G k m) (ξ : Fin m → k), ξ ≠ 0 → ‖T M L v g ξ‖ ≤ K * Real.exp (N * lnd g) * ∏ i, gz Nd M' ((g.inv *ᵥ ra ξ) i))
    (g : G k m) : ‖DualThetaSeries M L v g‖ₑ ≤ ENNReal.ofReal (K * Real.exp (N * lnd g)) * ThetaMajorantSum Nd M' g := by
  unfold DualThetaSeries ThetaMajorantSum
  rw [← ENNReal.tsum_mul_left]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun ξ => ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h g ξ.1 ξ.2)

theorem lintegral_Ps_mul_exp_lnd_le (hb : AdeleComponentProperties k) (hlm : Measurable (lnd : G k m → ℝ)) (M M' : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m)
    (v : (Fin m → EE k) → V) (N Nd : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (g : G k m) (ξ : Fin m → k), ξ ≠ 0 → ‖T M L v g ξ‖ ≤ K * Real.exp (N * lnd g) * ∏ i, gz Nd M' ((g.inv *ᵥ ra ξ) i))
    (x R : ℝ) (hd : ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ThetaMajorantSum Nd M' g ∂qm k m m ≤ ENNReal.ofReal R) :
    ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) * (Real.exp (-(N * lnd g)) : ℂ)‖ₑ ∂qm k m m ≤
      ENNReal.ofReal (K * Real.exp (-x) * R) := by
  have ms : MeasurableSet {g : G k m | lnd g ∈ Set.Icc x (x + 1)} := hlm measurableSet_Icc
  calc _ ≤ ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ENNReal.ofReal (K * Real.exp (-x)) * ThetaMajorantSum Nd M' g ∂qm k m m := by
        refine setLIntegral_mono' ms fun g hg => ?_
        have en : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := fun r hr => by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
        rw [enorm_mul, enorm_mul, en _ (Real.exp_pos _).le, en _ (Real.exp_pos _).le]
        calc ‖DualThetaSeries M L v g‖ₑ * ENNReal.ofReal (Real.exp (-lnd g)) * ENNReal.ofReal (Real.exp (-(N * lnd g))) ≤
              ENNReal.ofReal (K * Real.exp (N * lnd g)) * ThetaMajorantSum Nd M' g * ENNReal.ofReal (Real.exp (-lnd g)) *
                ENNReal.ofReal (Real.exp (-(N * lnd g))) := by
              gcongr; exact Ps_dec M M' L v N Nd K hK h g
          _ = ENNReal.ofReal (K * Real.exp (N * lnd g) * Real.exp (-lnd g) * Real.exp (-(N * lnd g))) * ThetaMajorantSum Nd M' g := by
              rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ K * Real.exp (N * lnd g) * Real.exp (-lnd g)),
                ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ K * Real.exp (N * lnd g))]
              ring
          _ ≤ ENNReal.ofReal (K * Real.exp (-x)) * ThetaMajorantSum Nd M' g := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              have e : K * Real.exp (N * lnd g) * Real.exp (-lnd g) * Real.exp (-(N * lnd g)) = K * Real.exp (-lnd g) := by
                have e' : Real.exp (N * lnd g) * Real.exp (-lnd g) * Real.exp (-(N * lnd g)) = Real.exp (-lnd g) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                rw [show K * Real.exp (N * lnd g) * Real.exp (-lnd g) * Real.exp (-(N * lnd g)) =
                  K * (Real.exp (N * lnd g) * Real.exp (-lnd g) * Real.exp (-(N * lnd g))) by ring, e']
              rw [e]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by have := hg.1; linarith)) hK
    _ = ENNReal.ofReal (K * Real.exp (-x)) * ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ThetaMajorantSum Nd M' g ∂qm k m m :=
        lintegral_const_mul _ (measurable_gaugeSum hb Nd M')
    _ ≤ ENNReal.ofReal (K * Real.exp (-x)) * ENNReal.ofReal R := mul_le_mul' le_rfl hd
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

end GeneralLinearForms.Proofs₂.UniformDecayContinuation
