import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.UnramifiedFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem rankinSelbergIntegrand_eq [AdeleTopologyProperties k] (hm : St_mat) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) (s : ℂ) (h : G k m) :
    wH c Φ h * co (-c) 0 (GammaMultiplicativity.tw Ξ χ) h * exp ((s - 1 / 2) * lnd h) = RankinSelbergIntegrand c Φ Ξ χ s h := by
  unfold RankinSelbergIntegrand ph
  rw [co_tw hm]; ring

theorem rankinSelbergIntegral_eq_integral [AdeleTopologyProperties k] (hm : St_mat) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) (s : ℂ) :
    UnfoldedPairIntegral c Φ Ξ χ s = ∫ h, RankinSelbergIntegrand c Φ Ξ χ s h ∂qm k m 0 := by
  unfold UnfoldedPairIntegral zt
  congr 1
  funext h
  exact rankinSelbergIntegrand_eq hm c Φ Ξ χ s h

theorem continuous_rankinSelbergIntegrand [AdeleTopologyProperties k] (ho : ReductionTheoryDef3) (hm : St_mat) (hl : AllIdeleLogNormProperties) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ)
    {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (s : ℂ) (hg : IsGaugeDominated (wH c Φ)) (h3 : Continuous Ξ) (h4 : IsInvariantRationalUnipotentFromRow m Ξ) : Continuous (RankinSelbergIntegrand c Φ Ξ χ s) :=
  (hg.1.mul (hC k m (-c) Ξ m h3 h4 0 (Nat.zero_le _)).1).mul (multiplicative_ph (m := m) ho hm hl hχ s).cont

theorem moderateGrowth_twist {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {r : ℕ} {Ξ : G k m → ℂ} (hMG : HasModerateGrowthOfOrder r Ξ) : HasModerateGrowthOfOrder r (GammaMultiplicativity.tw Ξ χ) := by
  obtain ⟨h1, C, h2⟩ := hMG
  refine ⟨h1.mul (hχ.cont.comp det_cont), C, fun g => ?_⟩
  unfold GammaMultiplicativity.tw
  rw [norm_mul, hχ.abs, mul_one]; exact h2 g

theorem rationalInvariant_twist {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {Ξ : G k m → ℂ} (hInv : IsInvariantRationalUnipotentFromRow m Ξ) : IsInvariantRationalUnipotentFromRow m (GammaMultiplicativity.tw Ξ χ) := by
  intro γ g hγ
  unfold GammaMultiplicativity.tw
  rw [hInv γ g hγ, map_mul, map_mul]
  have : χ (GeneralLinearGroup.det (rat γ : G k m)) = 1 := by
    have e : GeneralLinearGroup.det (rat γ : G k m) = Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
      ext
      simp [rat, GeneralLinearGroup.map, RingHom.map_det, RingHom.mapMatrix_apply]
    rw [e, hχ.triv]
  rw [this, one_mul]

theorem integrable_rankinSelbergIntegrand [AdeleTopologyProperties k] (ho : ReductionTheoryDef3) (hm : St_mat) (hl : AllIdeleLogNormProperties) (hC : EisensteinSums.MirabolicCoefficientProperties) (hw : WhittakerProductIntegrable) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ)
    {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (s : ℂ) (r : ℕ) (hg : IsGaugeDominated (wH c Φ)) (h1 : Continuous Φ) (h2 : IsInvariantRationalUnipotentFromRow (m + 1) Φ) (h3 : HasModerateGrowthOfOrder r Ξ) (h4 : IsInvariantRationalUnipotentFromRow m Ξ)
    (hf : ∫⁻ h, ‖wH c Φ h‖ₑ * ENNReal.ofReal (hN h ^ r * Real.exp ((s.re - 1 / 2) * lnd h)) ∂qm k m 0 < ⊤) :
    Integrable (RankinSelbergIntegrand c Φ Ξ χ s) (qm k m 0) := by
  have hE : Continuous fun h : G k m => exp ((s - 1 / 2) * lnd h) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (ho k m).lnd.1))
  have := (hw k m c (fun h => wH c Φ h * exp ((s - 1 / 2) * lnd h)) (GammaMultiplicativity.tw Ξ χ) r (hg.1.mul hE).measurable ?_ (moderateGrowth_twist hχ h3) (rationalInvariant_twist hχ h4) ?_).2.1
  · refine this.congr (Filter.Eventually.of_forall fun h => ?_)
    show wH c Φ h * exp ((s - 1 / 2) * lnd h) * co (-c) 0 (GammaMultiplicativity.tw Ξ χ) h = _
    rw [← rankinSelbergIntegrand_eq hm]; ring
  · intro y g hy
    show wH c Φ (y * g) * exp ((s - 1 / 2) * lnd (y * g)) = _ * (wH c Φ g * exp ((s - 1 / 2) * lnd g))
    rw [NE_wH_of_continuous_of_invQ hm hC c Φ h1 h2 y g hy, (ho k m).lnd.2.1, logNormDet_unipotent hm hl y hy, zero_add]; ring
  · refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun h => ?_)) hf
    rw [enorm_mul, mul_assoc, mul_comm (hN h ^ r), ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [← ofReal_norm_eq_enorm, Complex.norm_exp]
    congr 2
    simp

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
