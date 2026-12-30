import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.AdaptedSeminorm

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 Polynomial

theorem coneOfIndicatorApprox_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.ConeOfIndicatorApprox p := by
  intro _ CC _ _ V _ _ B A Γ μ _ hμ hB hΓ ⟨K0, h0⟩ _
  obtain ⟨W, n, A', K1, hK1, hW, hu, hA', hA, hlt, hle⟩ := exists_adapted_seminorm hμ hB A K0 h0
  refine ⟨μ / (2 * K1), by positivity, fun q q' y z c o hy hz hr ho hc hs i ε hε => ?_⟩
  have hzW : ∀ i k, z i k ∈ W := fun i k => (hz i).elim fun K hK => hW _ _ (hK k)
  have hoW : ∀ j, o j ∈ W := fun j => (ho j).elim fun K hK => hW _ _ (by simpa using hK 0)
  have hgr : ∀ (x : ℕ → W) (K : ℝ), (∀ k, B (x k) (K * μ ^ k)) → ∃ K : ℝ, ∀ k, n (x k) ≤ K * μ ^ k :=
    fun x K hK => ⟨K1 * max K 0, fun k => by
      rw [mul_assoc]
      exact hle _ _ (mul_nonneg (le_max_right _ _) (by positivity))
        (hB.mono _ _ _ (hK k) (by gcongr; exact le_max_left _ _))⟩
  have hA1 : ∀ x : W, ((A' x : W) : V) = A x := fun x => by simpa using hA' X x
  have h := seminorm_orbit_nonpos_of_separated hμ hΓ hu hA y (fun i k => ⟨z i k, hzW i k⟩) c (fun j => ⟨o j, hoW j⟩) hy
    (fun i => (hz i).elim fun K hK => hgr _ K hK)
    (fun i k => le_mul_of_forall_lt_le_mul (by positivity) fun K hK => by
      have hK0 : 0 ≤ K := (apply_nonneg n _).trans hK.le
      have e : 1 / 2 * μ * K = K1 * (μ / (2 * K1) * K) := by field_simp
      rw [e]
      refine hle _ _ (by positivity) ?_
      simpa [hA1] using hr i k K hK0 (hlt _ K hK))
    (fun j => (ho j).elim fun K hK => hgr _ K fun k => by rw [hA']; exact hK k) hc
    (by
      have := le_mul_of_forall_lt_le_mul (t := 0) hK1.le fun K hK => hle
        (∑ i, (⟨z i 0, hzW i 0⟩ : W) - ∑ j, (⟨o j, hoW j⟩ : W)) K hK.le (by simpa using hs K hK)
      simpa using this) i
  exact hlt ⟨z i 0, hzW i 0⟩ ε (h.trans_lt hε)

end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
