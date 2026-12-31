import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Line.MinorJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ClosureRegrouping

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Filter Topology Matrix

noncomputable section

theorem co_zero_zero_eq_zero_of_res0_eq_X_mul_atEveryPrime {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])}
    (hI : ∀ f g, Rep D.β (D.r n) f Ξ g → (∃ f', IsHolomorphicOverRadius D.β (D.r n) f' ∧ f = PowerSeries.X * f') →
      ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) = 0)
    {w : IteratedPowerSeries D.K} {f : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hf : D.IsLevelDecomposition₂ n ⊤ w Ξ f)
    (hv : ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ restrictYZero w = PowerSeries.X * v') : ∀ ξ ∈ Ξ, co (f ξ) 0 0 = 0 := fun ξ hξ => by
  have h1 := hI _ (fun a => restrictYZero (f a)) ⟨by rw [hf.1, map_sum]; simp only [map_mul, restrictYZero_planeExp],
    fun a ha => converges_restrictYZero_of_twoVarTate (D.r_pos n) (D.ρ_pos n) (hf.2 a ha).1⟩ hv ξ hξ
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_restrictYZero] at h1

theorem Rn_sum_mul_atEveryPrime {p : ℕ} [Fact p.Prime] {h m : ℕ} (D : PBAtEveryPrime p h) {n : ℕ} {F' : Subfield D.K}
    {Ξ : Finset (Fin h → ℤ_[p])} {c w : Fin m → IteratedPowerSeries D.K} {f : Fin m → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hc : ∀ i, D.lpP n F' (c i)) (hf : ∀ i, D.IsLevelDecomposition₂ n F' (w i) Ξ (f i)) :
    D.IsLevelDecomposition₂ n F' (∑ i, c i * w i) Ξ fun a => ∑ i, c i * f i a := by
  refine ⟨?_, fun a ha => D.lp_P_sum _ _ fun i _ => D.lp_P_mul (hc i) ((hf i).2 a ha)⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hf i).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
