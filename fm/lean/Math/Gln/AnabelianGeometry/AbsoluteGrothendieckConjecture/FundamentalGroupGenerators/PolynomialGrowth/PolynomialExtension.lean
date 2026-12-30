import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PolynomialGrowth.EntireFunctions

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
open Polynomial Filter Topology

theorem exists_polynomial_eq_off_finset_of_growth (D : Finset ℂ) (T : ℂ → ℂ) (hT : ∀ u ∉ D, DifferentiableAt ℂ T u) (K : ℝ) (c : ℕ)
    (hb : ∀ u ∉ D, ‖T u‖ ≤ K * (1 + ‖u‖) ^ c) : ∃ r : ℂ[X], ∀ u ∉ D, T u = r.eval u := by
  set p : ℂ[X] := ∏ d ∈ D, (X - C d) with hp
  set Φ : ℂ → ℂ := fun u => p.eval u * T u with hΦ
  have hp0 : ∀ u, p.eval u = 0 ↔ u ∈ D := by
    intro u
    rw [hp, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_eval_le_mul_pow_natDegree p
  have hK : ∀ u, ‖Φ u‖ ≤ ‖p.eval u‖ * (|K| * (1 + ‖u‖) ^ c) := by
    intro u
    by_cases hu : u ∈ D
    · simp [hΦ, (hp0 u).2 hu]
    · simp only [hΦ, norm_mul]
      refine mul_le_mul_of_nonneg_left ((hb u hu).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have hdiff : ∀ u ∉ D, DifferentiableAt ℂ Φ u := fun u hu =>
    (Polynomial.differentiable p u).mul (hT u hu)
  have hcont : ∀ d ∈ D, ContinuousAt Φ d := by
    intro d hd
    have hΦd : Φ d = 0 := by simp [hΦ, (hp0 d).2 hd]
    rw [ContinuousAt, hΦd]
    have h1 : Tendsto (fun u => ‖p.eval u‖ * (|K| * (1 + ‖u‖) ^ c)) (𝓝 d)
        (𝓝 (‖p.eval d‖ * (|K| * (1 + ‖d‖) ^ c))) :=
      ((p.continuous.norm).mul (continuous_const.mul
        ((continuous_const.add continuous_norm).pow c))).tendsto d
    rw [(hp0 d).2 hd, norm_zero, zero_mul] at h1
    exact squeeze_zero_norm hK h1
  have hdiffD : ∀ d ∈ D, DifferentiableAt ℂ Φ d := by
    intro d hd
    have hs : ((↑(D.erase d) : Set ℂ)ᶜ) ∈ 𝓝 d :=
      (D.erase d).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have hon : DifferentiableOn ℂ Φ ((↑(D.erase d) : Set ℂ)ᶜ \ {d}) := by
      intro u hu
      have hu' : u ∉ D := fun huD =>
        hu.1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hu.2 (Set.mem_singleton_iff.2 h), huD⟩))
      exact (hdiff u hu').differentiableWithinAt
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
      ⟨hon, hcont d hd⟩).differentiableAt hs
  have hent : Differentiable ℂ Φ := fun u =>
    if hu : u ∈ D then hdiffD u hu else hdiff u hu
  obtain ⟨Q, hQ⟩ := entire_eq_polynomial_of_polynomial_growth (p.natDegree + c) Φ hent ⟨Cp * |K|, fun u => by
    refine (hK u).trans ?_
    calc ‖p.eval u‖ * (|K| * (1 + ‖u‖) ^ c)
        ≤ (Cp * (1 + ‖u‖) ^ p.natDegree) * (|K| * (1 + ‖u‖) ^ c) :=
          mul_le_mul_of_nonneg_right (hCp u) (by positivity)
      _ = Cp * |K| * (1 + ‖u‖) ^ (p.natDegree + c) := by ring⟩
  have hdvd : p ∣ Q := by
    rw [hp]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab =>
      Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id hab) fun d hd => ?_
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, ← hQ d]
    simp [hΦ, (hp0 d).2 hd]
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, fun u hu => ?_⟩
  have h1 := hQ u
  rw [hr, eval_mul] at h1
  have hpu : p.eval u ≠ 0 := fun h => hu ((hp0 u).1 h)
  exact mul_left_cancel₀ hpu h1

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
