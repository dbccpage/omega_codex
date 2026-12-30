import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.RingHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.BinomialPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

def taylorRingHom (z : Fin g → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) :
    padicIntMvPowerSeries p g →+* MvPowerSeries (Fin g) ℂ_[p] where
  toFun := taylorShift p z
  map_one' := ((P3_proof (p := p)) g z hz 1 1).2.2
  map_mul' f f' := ((P3_proof (p := p)) g z hz f f').1
  map_zero' := by
    have := ((P3_proof (p := p)) g z hz 0 0).2.1
    rw [add_zero] at this
    linear_combination -this
  map_add' f f' := ((P3_proof (p := p)) g z hz f f').2.1

theorem taylorRingHom_apply (z : Fin g → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (f : padicIntMvPowerSeries p g) :
    taylorRingHom z hz f = taylorShift p z f := rfl

def polydiscEvalRingHom (z : Fin g → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) : padicIntMvPowerSeries p g →+* ℂ_[p] :=
  (constantCoeff : MvPowerSeries (Fin g) ℂ_[p] →+* ℂ_[p]).comp (taylorRingHom z hz)

theorem polydiscEvalRingHom_apply (z : Fin g → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (f : padicIntMvPowerSeries p g) :
    polydiscEvalRingHom z hz f = padicSeriesTaylorCoeff p z f 0 := by
  show constantCoeff (taylorShift p z f) = _
  rw [← coeff_zero_eq_constantCoeff_apply]
  rfl

theorem eval_binomialSeries_eq_tsum (z : Fin g → ℂ_[p]) (j : Fin g) (c : ℤ_[p]) :
    padicSeriesTaylorCoeff p z (onePlusXPadicPow p j c) 0 = ∑' m : ℕ, (rankOneBaseCp p).ι (Ring.choose c m) * z j ^ m := by
  classical
  unfold padicSeriesTaylorCoeff
  have hinj : Function.Injective (fun m : ℕ => Finsupp.single j m) := Finsupp.single_injective j
  have hf : Function.support (fun J : Fin g →₀ ℕ => (rankOneBaseCp p).ι (coeff J (onePlusXPadicPow p j c)) *
      ∏ i, (((J i).choose ((0 : Fin g →₀ ℕ) i) : ℕ) : ℂ_[p]) * z i ^ (J i - (0 : Fin g →₀ ℕ) i)) ⊆
      Set.range (fun m : ℕ => Finsupp.single j m) := by
    intro J hJ
    by_contra hr
    simp only [Function.mem_support, ne_eq] at hJ
    apply hJ
    rw [onePlusXPadicPow, AbsoluteGrothendieck.MultivariableSenOperator.Leaf.coeff_substX, if_neg (fun he => hr ⟨J j, he.symm⟩),
      map_zero, zero_mul]
  rw [← hinj.tsum_eq hf]
  refine tsum_congr fun m => ?_
  have hp : ∀ i, ((((Finsupp.single j m) i).choose ((0 : Fin g →₀ ℕ) i) : ℕ) : ℂ_[p]) *
      z i ^ ((Finsupp.single j m) i - (0 : Fin g →₀ ℕ) i) = z i ^ ((Finsupp.single j m) i) :=
    fun i => by simp
  simp only [hp]
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [Finsupp.single_apply, if_neg (Ne.symm hi), pow_zero])
    (fun hj => absurd (Finset.mem_univ j) hj), Finsupp.single_eq_same, onePlusXPadicPow,
    AbsoluteGrothendieck.MultivariableSenOperator.Leaf.coeff_substX, Finsupp.single_eq_same, if_pos rfl, coeff_padicBinomialSeries,
    Finsupp.single_eq_same, RingHom.id_apply]

theorem eval_binomialSeries_eq_one_of_rootOfUnity (n : ℕ) (z : Fin g → ℂ_[p]) (j : Fin g) (hz : (1 + z j) ^ (p ^ n) = 1)
    (c : ℤ_[p]) (hc : (p : ℤ_[p]) ^ n ∣ c) : padicSeriesTaylorCoeff p z (onePlusXPadicPow p j c) 0 = 1 := by
  rw [eval_binomialSeries_eq_tsum]
  have := AbsoluteGrothendieck.SenOperatorRankOne.Inst.binomial_tsum_rootOfUnity_eq_one n (1 + z j) hz c hc
  rwa [add_sub_cancel_left] at this

theorem eval_binomialSeries_one (z : Fin g → ℂ_[p]) (j : Fin g) :
    padicSeriesTaylorCoeff p z (onePlusXPadicPow p j 1) 0 = 1 + z j := by
  rw [eval_binomialSeries_eq_tsum, tsum_eq_sum (s := Finset.range 2) (fun m hm => ?_)]
  · simp [Finset.sum_range_succ, Ring.choose_zero_right, Ring.choose_one_right]
  · rw [Finset.mem_range, not_lt] at hm
    have h1 : (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := Nat.cast_one.symm
    rw [h1, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero,
      zero_mul]

theorem sub_root_norm (n : ℕ) (z : Fin g → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) :
    ∀ i, ‖z i‖ < 1 := fun i => by
  have := AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ n (1 + z i) (hz i)
  rwa [add_sub_cancel_left] at this

theorem sub_subX {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (i : Fin h) :
    latticeActionSubst p act σ (X i) = (∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) - 1 := by
  unfold latticeActionSubst
  rw [subst_X (sub_hs p _)]

theorem sub_psi_const {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (n : ℕ) (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p)
    (hσ : σ ∈ congruenceLevelSet p act n) (i : Fin h) :
    constantCoeff (shiftedActionSeries p act σ z i) = 0 := by
  classical
  have hz1 := sub_root_norm n z hz
  set E := polydiscEvalRingHom z hz1 with hEdef
  have hE : ∀ f, padicSeriesTaylorCoeff p z f 0 = E f := fun f => (polydiscEvalRingHom_apply z hz1 f).symm
  have hpw : ∀ j, E (onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) = if i = j then 1 + z i else 1 := by
    intro j
    have hd := hσ.2 i j
    have hsplit : latticeActionMatrixEntry p act σ i j = (if i = j then 1 else 0) +
        (latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0) := by ring
    rw [hsplit, padicBinomialPow_add, map_mul, ← hE, ← hE, eval_binomialSeries_eq_one_of_rootOfUnity n z j (hz j) _ hd, mul_one]
    split_ifs with hij
    · subst hij
      exact eval_binomialSeries_one z i
    · rw [padicBinomialPow_zero, hE, map_one]
  unfold shiftedActionSeries
  rw [map_sub, sub_subX, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply]
  show padicSeriesTaylorCoeff p z _ 0 - z i = 0
  rw [hE, map_sub, map_prod, map_one]
  simp only [hpw]
  rw [Finset.prod_ite_eq, if_pos (Finset.mem_univ _)]
  ring

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
