import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.AdditiveCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fix_inv_p (σ : padicInertiaSubgroup p) : σ • (p : ℂ_[p])⁻¹ = (p : ℂ_[p])⁻¹ := by
  show galoisExtendCompletion (σ : padicAbsGaloisGroup p) _ = _
  rw [map_inv₀, map_natCast]

theorem tor_pow_prime {h : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) : Tor p (ξ ^ p) := by
  obtain ⟨n, hn⟩ := hξ
  exact ⟨n, fun i => by rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hn i, one_pow]⟩

theorem log_ev_one {h : ℕ} {c : padicIntMvPowerSeries p h} (hc : constantCoeff c = 1) :
    padicLogSeries p (ev p 1 c) = 0 := by
  rw [ev_one_eq_constantCoeff, hc, show padicIntToComplexPadic p 1 = 1 from map_one _, padicLogSeries_one]

section
variable (hp : p ≠ 2) (hS : SenWeightRules p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
  {c ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} (hc1 : ∀ σ ∈ H, constantCoeff (c σ) = 1)
  (hν : ∀ σ ∈ H, IsIntegralLogarithm p (c σ) (ν σ))
include hp hS hH hc1 hν

theorem hasCocycleWeights_of_senW (γ : (Fin h → ℂ_[p]) → ℂ_[p]) (hs : HasCharacterSenWeights p c γ) : HasCocycleWeights p ν γ := by
  obtain ⟨hU, hZ, hR, hA, -, hM, -⟩ := hS hp
  refine ⟨?_, fun ξ hξ => ?_⟩
  · have h1 := hs 1 ⟨0, fun i => by simp⟩
    have h2 := hR _ (fun _ => (0 : ℂ_[p])) _ H hH (fun σ hσ => log_ev_one (hc1 σ hσ)) h1
    exact hU _ _ _ h2 hZ
  · have h1 := hs ξ hξ
    have h2 := hM _ _ _ H hH (fun σ _ => fix_inv_p σ) (hs (ξ ^ p) (tor_pow_prime hξ))
    have h3 := (hA _ _ _ _ h1 h2).2
    have e : γ ξ - (p : ℂ_[p])⁻¹ * γ (ξ ^ p) = γ ξ - γ (ξ ^ p) / p := by ring
    rw [e] at h3
    refine hR _ _ _ H hH (fun σ hσ => ?_) h3
    rw [ev_isIntegralLogarithm_eq hp (hc1 σ hσ) (hν σ hσ) hξ]
    ring

theorem senW_of_hasCocycleWeights (γ : (Fin h → ℂ_[p]) → ℂ_[p]) (hw : HasCocycleWeights p ν γ) : HasCharacterSenWeights p c γ := by
  obtain ⟨hU, hZ, hR, hA, -, hM, -⟩ := hS hp
  have key : ∀ (n : ℕ) (ξ : Fin h → ℂ_[p]), (∀ i, ξ i ^ p ^ n = 1) →
      HasSenWeight p (fun σ => padicLogSeries p (ev p ξ (c σ))) (γ ξ) := by
    intro n
    induction n with
    | zero =>
      intro ξ hξ
      have h1 : ξ = 1 := funext fun i => by simpa using hξ i
      subst h1
      rw [hw.1]
      exact hR _ _ _ H hH (fun σ hσ => (log_ev_one (hc1 σ hσ)).symm) hZ
    | succ n ih =>
      intro ξ hξ
      have hξp : ∀ i, (ξ ^ p) i ^ p ^ n = 1 := fun i => by
        rw [Pi.pow_apply, ← pow_mul, ← pow_succ']
        exact hξ i
      have h1 := ih (ξ ^ p) hξp
      have h2 := hw.2 ξ ⟨n + 1, hξ⟩
      have h3 := hM _ _ _ H hH (fun σ _ => fix_inv_p σ) h1
      have h4 := (hA _ _ _ _ h2 h3).1
      have e : γ ξ - γ (ξ ^ p) / p + (p : ℂ_[p])⁻¹ * γ (ξ ^ p) = γ ξ := by ring
      rw [e] at h4
      refine hR _ _ _ H hH (fun σ hσ => ?_) h4
      rw [ev_isIntegralLogarithm_eq hp (hc1 σ hσ) (hν σ hσ) ⟨n + 1, hξ⟩]
      ring
  intro ξ hξ
  obtain ⟨n, hn⟩ := hξ
  exact key n ξ hn

end

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
