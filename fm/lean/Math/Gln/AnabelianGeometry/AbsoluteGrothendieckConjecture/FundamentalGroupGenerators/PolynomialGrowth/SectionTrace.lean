import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PolynomialGrowth.PolynomialExtension

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
open Polynomial Filter Topology

section
variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]

theorem differentiableAt_sum_subgroup_section (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ) (H : Subgroup G)
    [DecidablePred (· ∈ H)] (s : ℂ → (R →ₐ[ℂ] ℂ)) (hs : IsHolomorphicSectionModSubgroup ρ x H (D : Set ℂ)ᶜ s) (f : R)
    (u0 : ℂ) (hu0 : u0 ∉ D) :
    DifferentiableAt ℂ (fun u => ∑ k : G, if k ∈ H then s u (ρ k f) else 0) u0 := by
  obtain ⟨ε, t, hε, ht, hrel⟩ := hs.2 u0 (by simpa using hu0)
  have hT' : DifferentiableOn ℂ (fun u => ∑ k : G, if k ∈ H then t u (ρ k f) else 0)
      (Metric.ball u0 ε) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    by_cases hk : k ∈ H
    · simpa [hk] using ht.2 (ρ k f)
    · simpa [hk] using differentiableOn_const (c := (0 : ℂ)) (s := Metric.ball u0 ε)
  refine (hT'.differentiableAt (Metric.ball_mem_nhds u0 hε)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds u0 hε, D.finite_toSet.isClosed.isOpen_compl.mem_nhds
    (show u0 ∈ (D : Set ℂ)ᶜ by simpa using hu0)] with u hub huD
  obtain ⟨h, hH, hR⟩ := hrel u huD hub
  have hR' : ∀ a : R, s u a = t u (ρ h a) := hR
  have e1 : ∀ k, (if k ∈ H then s u (ρ k f) else 0) =
      (fun k => if k ∈ H then t u (ρ k f) else 0) (h * k) := by
    intro k
    simp only [hR', map_mul, AlgEquiv.mul_apply, H.mul_mem_cancel_left hH]
  exact (Finset.sum_congr rfl fun k _ => e1 k).trans
    (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => rfl)

theorem norm_sum_subgroup_section_le (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ) (hS : Setup ρ x D) (H : Subgroup G)
    [DecidablePred (· ∈ H)] (s : ℂ → (R →ₐ[ℂ] ℂ)) (hs1 : ∀ u ∉ D, s u x = u) (f : R) :
    ∃ K : ℝ, ∃ c : ℕ, ∀ u ∉ D,
      ‖∑ k : G, if k ∈ H then s u (ρ k f) else 0‖ ≤ K * (1 + ‖u‖) ^ c := by
  choose q hq hq0 using fun k : G => hS.int (ρ k f)
  choose Ck ck hCk using fun k : G => exists_polynomial_bound_of_integral x (ρ k f) (q k) (hq k) (hq0 k)
  refine ⟨∑ k, |Ck k|, ∑ k, ck k, fun u hu => ?_⟩
  have t1 : 1 ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : ‖s u (ρ k f)‖ ≤ |Ck k| * (1 + ‖u‖) ^ (∑ k, ck k) := by
    have h0 := hCk k (s u)
    rw [hs1 u hu] at h0
    refine h0.trans ?_
    calc Ck k * (1 + ‖u‖) ^ ck k ≤ |Ck k| * (1 + ‖u‖) ^ ck k :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1
          (Finset.single_le_sum (f := ck) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)))
          (abs_nonneg _)
  split_ifs
  · exact h1
  · rw [norm_zero]; positivity

end

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
