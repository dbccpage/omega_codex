import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.NormStatement

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityNorm

variable (K : Type) [NormedField K] [IsUltrametricDist K]

def NewtonN2 : Prop :=
  ∀ (r s N : ℕ) (a : Fin r → K) (b : Fin s → K) (ε : ℝ), 0 ≤ ε →
    (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    (∀ i, 1 ≤ i → i ≤ N → ‖NewtonIdentityPowerSums.ps a i - NewtonIdentityPowerSums.ps b i‖ ≤ ε) →
    ∀ k, k ≤ N → ‖(k.factorial : K) * (NewtonIdentityPowerSums.es a k - NewtonIdentityPowerSums.es b k)‖ ≤ ε

theorem two_fact (r' : ℕ) (h : 2 ≤ r') : ‖(r'.factorial : K)‖ ≤ ‖(2 : K)‖ := by
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (by norm_num : 0 < 2) h
  rw [ht]; push_cast
  rw [norm_mul]
  calc ‖(2 : K)‖ * ‖(t : K)‖ ≤ ‖(2 : K)‖ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one K t) (norm_nonneg _)
    _ = ‖(2 : K)‖ := mul_one _

theorem endN_of (hN : NewtonN2 K) (hT : TargetN K) (hF : FinalN K) : EndN K := by
  intro r s r' a aV μ b γ ρ ε hr hs h2 hρ hργ ha haV hb hbγ hsub hμ hV hU hε
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hV 1 le_rfl (by norm_num))
  have hρ0 : 0 ≤ ρ := hμ ▸ norm_nonneg _
  have hb2 : ε < ‖(2 : K)‖ * ρ ^ 2 := by
    refine lt_of_lt_of_le hε ?_
    exact mul_le_mul (two_fact K r' h2) (pow_le_pow_of_le_one hρ0 hρ h2) (pow_nonneg hρ0 _)
      (norm_nonneg _)
  obtain ⟨j, hj⟩ := hT aV μ ρ ε haV hμ hV hb2
  exact hF r s r' a b γ ρ ε hr hs hρ hργ (hsub j hj) hbγ
    (fun k hk => hN r s r' a b ε hε0 ha hb hU k hk) hε

end NewtonIdentityNorm
end G
end PadicSections
