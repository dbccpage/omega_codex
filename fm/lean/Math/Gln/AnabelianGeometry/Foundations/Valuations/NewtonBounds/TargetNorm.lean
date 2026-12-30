import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.NormStatement

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityNorm

variable {K : Type} [NormedField K] [IsUltrametricDist K]

private lemma ultrametric_norm_sub_le_max₈ (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.norm_add_le_max x (-y)
  rwa [norm_neg, ← sub_eq_add_neg] at h

private lemma ultrametric_norm_add_le_max₂ (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

private lemma ultrametric_norm_two_le_one : ‖(2 : K)‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using h

theorem targetN_holds : TargetN K := by
  intro a μ ρ ε ha hμ hps hk
  have h1 := hps 1 le_rfl one_le_two
  have h2 := hps 2 one_le_two le_rfl
  simp only [NewtonIdentityPowerSums.ps, Fin.sum_univ_two, pow_one] at h1 h2
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) h1
  have hρ0 : 0 ≤ ρ := hμ ▸ norm_nonneg μ
  have h2le := ultrametric_norm_two_le_one (K := K)
  have hsq : ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ 2‖ ≤ 1 := by
    intro x hx
    rw [norm_pow]
    nlinarith [norm_nonneg x]
  have hρ1 : ρ ≤ 1 := by
    by_contra hρ
    push Not at hρ
    have hμ2 : ‖μ ^ 2‖ = ρ ^ 2 := by rw [norm_pow, hμ]
    have hp : ‖a 0 ^ 2 + a 1 ^ 2‖ ≤ 1 :=
      le_trans (ultrametric_norm_add_le_max₂ _ _) (max_le (hsq _ (ha 0)) (hsq _ (ha 1)))
    have hne : ‖a 0 ^ 2 + a 1 ^ 2‖ ≠ ‖μ ^ 2‖ := by
      rw [hμ2]; nlinarith
    have heq : ‖a 0 ^ 2 + a 1 ^ 2 - μ ^ 2‖ = ρ ^ 2 := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
        norm_neg, hμ2]
      exact max_eq_right (by nlinarith)
    rw [heq] at h2
    have : ‖(2 : K)‖ * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    linarith
  have hε1 : ε ≤ 1 := by
    have : ‖(2 : K)‖ * ρ ^ 2 ≤ 1 := by
      have : ρ ^ 2 ≤ 1 := by nlinarith
      nlinarith [norm_nonneg (2 : K), sq_nonneg ρ]
    linarith
  by_contra hne
  push Not at hne
  have hd : ∀ j, ρ ≤ ‖a j - μ‖ := by
    intro j
    by_contra h
    push Not at h
    apply hne j
    have h' : ‖a j - μ‖ < ‖μ‖ := by rwa [hμ]
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a j - μ) (y := μ) (ne_of_lt h')
    rw [sub_add_cancel, max_eq_right (le_of_lt h')] at this
    rw [this, hμ]
  have hid : (2 : K) * ((a 0 - μ) * (a 1 - μ)) =
      (a 0 + a 1 - μ) ^ 2 - (a 0 ^ 2 + a 1 ^ 2 - μ ^ 2) := by ring
  have hlow : ‖(2 : K)‖ * ρ ^ 2 ≤ ‖(2 : K) * ((a 0 - μ) * (a 1 - μ))‖ := by
    rw [norm_mul, norm_mul, sq]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_mul (hd 0) (hd 1) hρ0 (norm_nonneg _)
  have hup : ‖(2 : K) * ((a 0 - μ) * (a 1 - μ))‖ ≤ ε := by
    rw [hid]
    refine le_trans (ultrametric_norm_sub_le_max₈ _ _) (max_le ?_ h2)
    rw [norm_pow]
    nlinarith [norm_nonneg (a 0 + a 1 - μ)]
  linarith

end NewtonIdentityNorm
end G
end PadicSections
