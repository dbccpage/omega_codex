import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.FloorFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top MvPowerSeries
  Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicIntToComplexPadic_zero₂ : padicIntToComplexPadic p 0 = 0 := map_zero _

theorem padicIntToComplexPadic_one₂ : padicIntToComplexPadic p 1 = 1 := map_one _

theorem finsupp_fin_one_apply_injective : Function.Injective (fun M : Fin 1 →₀ ℕ => M 0) := by
  intro M N h
  refine Finsupp.ext fun i => ?_
  fin_cases i
  exact h

theorem eval_one_variable_eq_tsum (ξ : ℂ_[p]) (m : padicIntMvPowerSeries p 1) :
    ev p ![ξ] m = ∑' M : Fin 1 →₀ ℕ, (rankOneBaseCp p).ι (coeff M m) * (ξ - 1) ^ (M 0) := by
  simp only [ev, evalPadicIntSeries, Fin.prod_univ_one, Matrix.cons_val_zero]

theorem norm_rootOfUnity_sub_one_lt_one₂ (hEV : GroupRingEvaluationRules p) {n : ℕ} {ξ : ℂ_[p]} (hξ : ξ ^ p ^ n = 1) : ‖ξ - 1‖ < 1 := by
  have h := (hEV 1).2.2 n ![ξ] (fun i => by fin_cases i; simpa using hξ)
  obtain ⟨⟨E, hE, -, hX⟩, -, -, hn, -, -⟩ := h
  have h1 := hn (X 0)
  rw [← hE, hX, constantCoeff_X, padicIntToComplexPadic_zero₂, sub_zero] at h1
  simpa using h1

theorem sum_mul_sum_mul_sum_comm {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ) (A : α → ℂ_[p])
    (B : β → ℂ_[p]) (d : γ → ℂ_[p]) (y : α → β → γ → ℂ_[p]) :
    ∑ x ∈ s, A x * ∑ j ∈ t, B j * ∑ a ∈ u, d a * y x j a =
      ∑ a ∈ u, d a * ∑ x ∈ s, A x * ∑ j ∈ t, B j * y x j a := by
  calc ∑ x ∈ s, A x * ∑ j ∈ t, B j * ∑ a ∈ u, d a * y x j a
      = ∑ x ∈ s, ∑ j ∈ t, ∑ a ∈ u, A x * (B j * (d a * y x j a)) := by
        simp only [Finset.mul_sum]
    _ = ∑ x ∈ s, ∑ a ∈ u, ∑ j ∈ t, A x * (B j * (d a * y x j a)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ a ∈ u, ∑ x ∈ s, ∑ j ∈ t, A x * (B j * (d a * y x j a)) := Finset.sum_comm
    _ = ∑ a ∈ u, d a * ∑ x ∈ s, A x * ∑ j ∈ t, B j * y x j a := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun j _ => by ring

def traceFunctionalOnPower (p : ℕ) [Fact p.Prime] (n k : ℕ) : ℂ_[p] :=
  ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], ζ * (ζ - 1)⁻¹ *
    ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * (ζ ^ p ^ i - 1) ^ k

def traceFunctionalIntValue (p n k : ℕ) : ℤ := ∑ a ∈ Finset.range (k + 1), signedBinomialCoeff k a * ((floorMultiplePow p a n : ℤ) - a)

theorem traceFunctionalOnPower_eq_intValue {n : ℕ} (hn : 0 < n) {ζ0 : ℂ_[p]} (hζ0 : IsPrimitiveRoot ζ0 (p ^ n)) {k : ℕ}
    (hk : 1 ≤ k) : traceFunctionalOnPower p n k = ((traceFunctionalIntValue p n k : ℤ) : ℂ_[p]) := by
  unfold traceFunctionalOnPower
  have e : ∀ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], ζ * (ζ - 1)⁻¹ *
      ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * (ζ ^ p ^ i - 1) ^ k =
      ζ * (ζ - 1)⁻¹ * ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ *
        ∑ a ∈ Finset.range (k + 1), ((signedBinomialCoeff k a : ℤ) : ℂ_[p]) * ((ζ ^ p ^ i) ^ a - 1) := by
    intro ζ _
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [sub_one_pow_eq_sum_signedBinomialCoeff _ k hk]
  rw [Finset.sum_congr rfl e, sum_mul_sum_mul_sum_comm]
  have e2 : ∀ a ∈ Finset.range (k + 1), ((signedBinomialCoeff k a : ℤ) : ℂ_[p]) *
      ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p], ζ * (ζ - 1)⁻¹ *
        ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ((ζ ^ p ^ i) ^ a - 1) =
      ((signedBinomialCoeff k a : ℤ) : ℂ_[p]) * (((floorMultiplePow p a n : ℕ) : ℂ_[p]) - (a : ℂ_[p])) := by
    intro a _
    rw [sum_primitiveRoots_eq_floorMultiplePow_sub hn hζ0 a]
  rw [Finset.sum_congr rfl e2, traceFunctionalIntValue]
  push_cast
  rfl

theorem pow_dvd_traceFunctionalIntValue_add (n k : ℕ) (hk : 1 ≤ k) :
    (p : ℤ) ^ n ∣ traceFunctionalIntValue p n k + (if k = 1 then 1 else 0) := by
  refine ⟨∑ a ∈ Finset.range (k + 1), signedBinomialCoeff k a * ((a / p ^ n : ℕ) : ℤ), ?_⟩
  rw [← sum_signedBinomialCoeff_mul k hk, traceFunctionalIntValue, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold floorMultiplePow
  push_cast
  ring

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
