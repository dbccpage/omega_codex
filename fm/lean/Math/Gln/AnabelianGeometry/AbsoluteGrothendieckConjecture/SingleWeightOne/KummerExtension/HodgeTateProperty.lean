import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.CocycleExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology

namespace AbsoluteGrothendieck.MultivariableSenOperator.Inst

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

theorem kummerExtPeriod_ex (hp3 : 3 ≤ p) : ∃ δ : ℂ_[p],
    ∀ σ, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ - δ = (rankOneBaseCp p).ι (kummerCocycleOfP p σ) := by
  obtain ⟨x, H, hH, hx⟩ := twistedCocycleCoboundaryOpen_of_kerChi (cocycle_coboundary_on_ker_chi (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3)) (twisted_cocycle_coboundary_of_zero_on_ker hp3)
    (kummerCocycleOfP p) kummerCocycleOfP_mul kummerCocycleOfP_small
  refine twisted_coboundary_of_open_subgroup (fun σ => (rankOneBaseCp p).ι (kummerCocycleOfP p σ)) ?_ H hH (-x) ?_
  · intro σ τ
    simp only [kummerCocycleOfP_mul, map_add, map_mul, padicInertiaSubgroup_smul_padicInt_coe]
  · intro σ hσ
    have e := hx σ hσ
    rw [padicInertia_smul_neg]
    linear_combination -e

def kummerExtPeriod (hp3 : 3 ≤ p) : ℂ_[p] := Classical.choose (kummerExtPeriod_ex p hp3)

theorem kummerExtPeriod_spec (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) :
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • kummerExtPeriod p hp3 - kummerExtPeriod p hp3 =
      (rankOneBaseCp p).ι (kummerCocycleOfP p σ) :=
  Classical.choose_spec (kummerExtPeriod_ex p hp3) σ

theorem exists_chi_eq_one_kummerCocycle_ne_zero (hp3 : 3 ≤ p) : ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ kummerCocycleOfP p σ ≠ 0 := by
  obtain ⟨σ, hχ, hU⟩ := kummerCocycleMatrix_not_factor_through_cyclotomic (p := p) hp3
  refine ⟨σ, hχ, fun h => hU ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kummerCocycleMatrix, hχ, h]

theorem c_continuous : Continuous (kummerCocycleOfP p) :=
  cocycle_continuous_of_tendsto_zero kummerCocycleOfP_mul (tendsto_zero_of_eventually_prime_pow_dvd kummerCocycleOfP_small)

theorem kummerExtPeriod_notQ (hp3 : 3 ≤ p) (q : ℚ_[p]) :
    kummerExtPeriod p hp3 ≠ algebraMap ℚ_[p] ℂ_[p] q := by
  intro hq
  obtain ⟨σ, hχ, hc⟩ := exists_chi_eq_one_kummerCocycle_ne_zero p hp3
  have e := kummerExtPeriod_spec p hp3 σ
  rw [hχ, map_one, one_mul, hq, padicInertia_smul_algebraMap, sub_self] at e
  apply hc
  have e' : algebraMap ℚ_[p] ℂ_[p] ((kummerCocycleOfP p σ : ℤ_[p]) : ℚ_[p]) = 0 := e.symm
  exact PadicInt.coe_eq_zero.mp ((map_eq_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective).1 e')

theorem hodgeTate_kummer_extension (hp3 : 3 ≤ p) :
    isHodgeTateLatticeAction p 1 (cocycleExtAction (p := p) kummerCocycleOfP_mul) (cocycleExtLinearForm (kummerExtPeriod p hp3)) cocycleExtSecondCoord := by
  obtain ⟨σ, hχ, hc⟩ := exists_chi_eq_one_kummerCocycle_ne_zero p hp3
  exact hodgeTate_cocycleExtAction kummerCocycleOfP_mul (c_continuous p) _ (kummerExtPeriod_spec p hp3) σ hχ hc

theorem kummer_extension_hodgeTate_description (hp3 : 3 ≤ p) :
    ∃ (c : padicInertiaSubgroup p → ℤ_[p]) (δ : ℂ_[p])
      (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + 1) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + 1)))
      (c0 : padicRationalSpace p (1 + 1) →+ ℂ_[p]) (up : Fin 1 → (padicRationalSpace p (1 + 1) →+ ℂ_[p])),
      IsKummerCocycleOfPrime p (pPowerRootOfP p) (compatRootOfUnity p) c ∧
      (∀ σ a, act σ a = ![((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) * a 0 + ((c σ : ℤ_[p]) : ℚ_[p]) * a 1,
        a 1]) ∧
      (∀ σ, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ - δ = (rankOneBaseCp p).ι (c σ)) ∧
      (∀ q : ℚ_[p], δ ≠ algebraMap ℚ_[p] ℂ_[p] q) ∧
      (∀ a, c0 a = algebraMap ℚ_[p] ℂ_[p] (a 0) + δ * algebraMap ℚ_[p] ℂ_[p] (a 1)) ∧
      (∀ a, up 0 a = algebraMap ℚ_[p] ℂ_[p] (a 1)) ∧
      isHodgeTateLatticeAction p 1 act c0 up := by
  refine ⟨kummerCocycleOfP p, kummerExtPeriod p hp3, cocycleExtAction kummerCocycleOfP_mul, cocycleExtLinearForm (kummerExtPeriod p hp3),
    cocycleExtSecondCoord, ⟨pPowerRootOfP_zero, pPowerRootOfP_succ, rfl, ?_, compatRootOfUnity_succ, kummerCocycleOfP_spec⟩, ?_,
    kummerExtPeriod_spec p hp3, kummerExtPeriod_notQ p hp3, fun a => rfl, fun a => rfl, hodgeTate_kummer_extension p hp3⟩
  · exact (compatRootOfUnity_one (p := p)).ne_one (by rw [pow_one]; exact hp.out.one_lt)
  · intro σ a
    funext i
    fin_cases i
    · exact cocycleExtAction_zero kummerCocycleOfP_mul σ a
    · exact cocycleExtAction_one kummerCocycleOfP_mul σ a

end AbsoluteGrothendieck.MultivariableSenOperator.Inst
