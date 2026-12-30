import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.LogarithmsAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.Evaluation

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem evZ_iA_eq_taylorCoeff_zero {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) :
    evZ p ζ (iA p f) = padicSeriesTaylorCoeff p (fun i => ζ i - 1) f 0 := by
  unfold evZ AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalCpPowerSeries padicSeriesTaylorCoeff iA
  refine tsum_congr fun J => ?_
  simp [coeff_map]

theorem constantCoeff_taylorShift {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) :
    constantCoeff (taylorShift p z f) = padicSeriesTaylorCoeff p z f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  rfl

theorem taylorCoeff_zero_mul {h : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, ‖z i‖ < 1) (f g : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p z (f * g) 0 = padicSeriesTaylorCoeff p z f 0 * padicSeriesTaylorCoeff p z g 0 := by
  have e := congrArg constantCoeff (P3_proof h z hz f g).1
  rw [map_mul, constantCoeff_taylorShift, constantCoeff_taylorShift, constantCoeff_taylorShift] at e
  exact e

theorem taylorCoeff_zero_one {h : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, ‖z i‖ < 1) :
    padicSeriesTaylorCoeff p z (1 : padicIntMvPowerSeries p h) 0 = 1 := by
  have e := congrArg constantCoeff (P3_proof h z hz 1 1).2.2
  rw [constantCoeff_taylorShift, map_one] at e
  exact e

variable {h : ℕ} {ζ : Fin h → ℂ_[p]} {n : ℕ}

theorem taylorCoeff_zero_pw_natCast (hn : ∀ i, ζ i ^ p ^ n = 1) (j : Fin h) (m : ℕ) :
    padicSeriesTaylorCoeff p (fun i => ζ i - 1) (onePlusXPadicPow p j (m : ℤ_[p])) 0 = ζ j ^ m := by
  have hz : ∀ i, ‖ζ i - 1‖ < 1 := norm_torsionPoint_sub_one_lt_one ⟨n, hn⟩
  induction m with
  | zero => rw [Nat.cast_zero, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_zero, taylorCoeff_zero_one hz, pow_zero]
  | succ m ih =>
    rw [Nat.cast_succ, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_add, taylorCoeff_zero_mul hz, ih, eval_binomialSeries_one, pow_succ]
    congr 1
    ring

theorem taylorCoeff_zero_pw_eq_pow_appr (hn : ∀ i, ζ i ^ p ^ n = 1) (j : Fin h) (c : ℤ_[p]) :
    padicSeriesTaylorCoeff p (fun i => ζ i - 1) (onePlusXPadicPow p j c) 0 = ζ j ^ (PadicInt.appr c n) := by
  have hz : ∀ i, ‖ζ i - 1‖ < 1 := norm_torsionPoint_sub_one_lt_one ⟨n, hn⟩
  have hd : (p : ℤ_[p]) ^ n ∣ c - PadicInt.appr c n :=
    Ideal.mem_span_singleton.1 (PadicInt.appr_spec n c)
  have e : c = (PadicInt.appr c n : ℤ_[p]) + (c - PadicInt.appr c n) := by ring
  rw [e, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_add, taylorCoeff_zero_mul hz, taylorCoeff_zero_pw_natCast hn,
    eval_binomialSeries_eq_one_of_rootOfUnity n _ j (by simpa using hn j) _ hd, mul_one, ← e]

theorem evZ_th_eq_prod_pow_appr (hn : ∀ i, ζ i ^ p ^ n = 1) (a : Fin h → ℤ_[p]) :
    evZ p ζ (iA p (th p a)) = ∏ j, ζ j ^ (PadicInt.appr (a j) n) := by
  have hz : ∀ i, ‖ζ i - 1‖ < 1 := norm_torsionPoint_sub_one_lt_one ⟨n, hn⟩
  rw [evZ_iA_eq_taylorCoeff_zero]
  unfold th
  have key : ∀ s : Finset (Fin h), padicSeriesTaylorCoeff p (fun i => ζ i - 1) (∏ j ∈ s, onePlusXPadicPow p j (a j)) 0 =
      ∏ j ∈ s, ζ j ^ (PadicInt.appr (a j) n) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, taylorCoeff_zero_one hz]
    | insert b s hb ih => rw [Finset.prod_insert hb, Finset.prod_insert hb, taylorCoeff_zero_mul hz, ih, taylorCoeff_zero_pw_eq_pow_appr hn]
  exact key _

theorem torsion_evZ_iA_th_pow_eq_one (hn : ∀ i, ζ i ^ p ^ n = 1) (a : Fin h → ℤ_[p]) :
    evZ p ζ (iA p (th p a)) ^ p ^ n = 1 := by
  rw [evZ_th_eq_prod_pow_appr hn, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, hn j, one_pow]

theorem addChar_smul_single_eq_pow_appr (ψ : AddChar (Fin h → ℤ_[p]) ℂ_[p]) {K : ℕ} (hψ : ∀ a, ψ a ^ p ^ K = 1)
    (j : Fin h) (c : ℤ_[p]) : ψ (c • Pi.single j 1) = ψ (Pi.single j 1) ^ (PadicInt.appr c K) := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec K c)
  have e : c • (Pi.single j 1 : Fin h → ℤ_[p]) =
      (PadicInt.appr c K) • (Pi.single j 1 : Fin h → ℤ_[p]) + (p ^ K) • (d • Pi.single j 1) := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, ← add_smul]
    congr 1
    push_cast
    linear_combination -hd
  rw [e, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, hψ, mul_one]

theorem evZ_iA_th_eq_addChar {h : ℕ} {ζ : Fin h → ℂ_[p]} {n : ℕ} (hn : ∀ i, ζ i ^ p ^ n = 1)
    (ψ : AddChar (Fin h → ℤ_[p]) ℂ_[p])
    (hψ : ∃ k : ℕ, ∀ a, ψ a ^ p ^ k = 1) (hζ : ∀ i, ζ i = ψ (Pi.single i 1)) (a : Fin h → ℤ_[p]) :
    evZ p ζ (iA p (th p a)) = ψ a := by
  classical
  obtain ⟨k, hk⟩ := hψ
  have hK : ∀ b, ψ b ^ p ^ (n + k) = 1 := fun b => by
    rw [pow_add, pow_mul', hk, one_pow]
  have hnK : ∀ i, ζ i ^ p ^ (n + k) = 1 := fun i => by
    rw [pow_add, pow_mul, hn i, one_pow]
  rw [evZ_th_eq_prod_pow_appr hnK]
  have ea : a = ∑ j, a j • (Pi.single j 1 : Fin h → ℤ_[p]) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ea]
  have key : ∀ s : Finset (Fin h), ψ (∑ j ∈ s, a j • (Pi.single j 1 : Fin h → ℤ_[p])) =
      ∏ j ∈ s, ψ (a j • (Pi.single j 1 : Fin h → ℤ_[p])) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
    | insert b s hb ih => rw [Finset.sum_insert hb, AddChar.map_add_eq_mul, ih, Finset.prod_insert hb]
  rw [key]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [addChar_smul_single_eq_pow_appr ψ hK, ← hζ]

end
end AbsoluteGrothendieck.TransportRankOne.Res
