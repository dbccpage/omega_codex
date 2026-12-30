import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.MeanScalarSum

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem norm_one_add_sq_mul_natCast (j : ℕ) : ‖((1 + (p : ℤ_[p]) ^ 2 * j : ℤ_[p]) : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.norm_def]
  apply lb_norm_one_of
  rw [add_sub_cancel_left]
  refine lt_of_le_of_lt ?_ (invPrimePow_lt_one (p := p) (n := 2) (by norm_num))
  rw [PadicInt.norm_le_pow_iff_mem_span_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem lb_norm_z (a : ℤ_[p]) : ‖(a : ℚ_[p])‖ ≤ 1 := by
  rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one a

theorem lb_norm_unit_mul {u x : ℚ_[p]} (hu : ‖u‖ = 1) : ‖u * x‖ = ‖x‖ := by
  rw [norm_mul, hu, one_mul]

theorem lb_scalar {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (hD1 : AddCharIntegerKernelFacts p) (hU3 : PrincipalUnitUniqueExponent p)
    {K n : ℕ} (hK : 2 ≤ K) (hn : K ≤ n) {ρ : ℤ_[p]} (hρ : ‖ρ - 1‖ = InvPrimePow₂ p K) {β : ℚ_[p]}
    (hβ : ‖β‖ = 1) {σ σ' γ : ℤ_[p]} (hσ1 : ‖σ‖ = 1) (hσ' : ‖σ' - 1‖ ≤ InvPrimePow₂ p 2)
    (hσ : ‖σ - γ * σ'‖ ≤ InvPrimePow₂ p K) (d₀ d₁ : ℤ_[p]) :
    ∑ j ∈ Finset.range (p ^ (n - 2)), ∑ t ∈ Finset.range (p ^ (n - K)),
      e (β * ((((1 + (p : ℤ_[p]) ^ 2 * j) * (ρ ^ t * (σ * d₀) + σ' * (d₁ - γ * d₀)) : ℤ_[p]) :
        ℚ_[p]) / (p : ℚ_[p]) ^ n)) =
      ((p ^ (n - K) : ℕ) : ℂ_[p]) * ((p ^ (n - 2) : ℕ) : ℂ_[p]) *
        (e (β * ((d₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n)) *
          (if ‖d₀‖ ≤ InvPrimePow₂ p (n - K) ∧ ‖d₁‖ ≤ InvPrimePow₂ p (n - 2) then 1 else 0)) := by
  have hq0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hσ'1 : ‖σ'‖ = 1 := lb_norm_one_of (hσ'.trans_lt (invPrimePow_lt_one (by norm_num)))
  set cj : ℕ → ℚ_[p] := fun j => ((1 + (p : ℤ_[p]) ^ 2 * j : ℤ_[p]) : ℚ_[p]) with hcj
  have hcj1 : ∀ j, ‖cj j‖ = 1 := fun j => norm_one_add_sq_mul_natCast j
  have hcjv : ∀ j : ℕ, cj j = 1 + (p : ℚ_[p]) ^ 2 * (j : ℚ_[p]) := by intro j; simp only [hcj]; push_cast; ring
  set W : ℕ → ℚ_[p] := fun j => β * cj j * (σ : ℚ_[p]) * (d₀ : ℚ_[p]) / (p : ℚ_[p]) ^ n with hW
  set V : ℕ → ℚ_[p] := fun j => β * cj j * (σ' : ℚ_[p]) * ((d₁ : ℚ_[p]) - γ * d₀) / (p : ℚ_[p]) ^ n with hV
  set Z : ℚ_[p] := β * (σ' : ℚ_[p]) * (d₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n with hZ
  have hσ1q : ‖(σ : ℚ_[p])‖ = 1 := by rw [← PadicInt.norm_def]; exact hσ1
  have hσ'1q : ‖(σ' : ℚ_[p])‖ = 1 := by rw [← PadicInt.norm_def]; exact hσ'1
  have step1 : ∀ j t : ℕ, e (β * ((((1 + (p : ℤ_[p]) ^ 2 * j) * (ρ ^ t * (σ * d₀) +
      σ' * (d₁ - γ * d₀)) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)) =
      e (((ρ ^ t : ℤ_[p]) : ℚ_[p]) * W j) * e (V j) := by
    intro j t
    rw [← he.1]; congr 1; simp only [hW, hV, hcj]; push_cast; ring
  have hWn : ∀ j, ‖(p : ℚ_[p]) ^ n * W j‖ ≤ 1 := by
    intro j
    have : (p : ℚ_[p]) ^ n * W j = β * cj j * (σ : ℚ_[p]) * (d₀ : ℚ_[p]) := by
      simp only [hW]; field_simp
    rw [this, norm_mul, norm_mul, norm_mul, hβ, hcj1, hσ1q]; simpa using lb_norm_z d₀
  have hWK : ∀ j, ‖(p : ℚ_[p]) ^ K * W j‖ = ‖(p : ℚ_[p]) ^ K * ((d₀ : ℚ_[p]) / (p : ℚ_[p]) ^ n)‖ := by
    intro j
    have : (p : ℚ_[p]) ^ K * W j = (β * cj j * (σ : ℚ_[p])) * ((p : ℚ_[p]) ^ K * ((d₀ : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
      simp only [hW]; ring
    rw [this, norm_mul, norm_mul, norm_mul, hβ, hcj1, hσ1q]; ring
  have step2 : ∀ j : ℕ, ∑ t ∈ Finset.range (p ^ (n - K)),
      e (((ρ ^ t : ℤ_[p]) : ℚ_[p]) * W j) * e (V j) =
      e (V j) * (e (W j) * (if ‖d₀‖ ≤ InvPrimePow₂ p (n - K) then ((p ^ (n - K) : ℕ) : ℂ_[p]) else 0)) := by
    intro j
    rw [← Finset.sum_mul, lb_tsum he hU3 hρ hK hn (W j) (hWn j),
      lb_lin_sum he hD1 (W j) K n hn (hWn j)]
    simp only [hWK j, lb_norm_le_iff d₀ n K hn]
    ring
  simp_rw [step1]
  rw [Finset.sum_congr rfl (fun j _ => step2 j)]
  by_cases c0 : ‖d₀‖ ≤ InvPrimePow₂ p (n - K)
  · simp only [c0, if_true, true_and]
    have step3 : ∀ j : ℕ, e (V j) * (e (W j) * ((p ^ (n - K) : ℕ) : ℂ_[p])) =
        ((p ^ (n - K) : ℕ) : ℂ_[p]) * e ((1 + (p : ℚ_[p]) ^ 2 * (j : ℚ_[p])) * Z) := by
      intro j
      obtain ⟨r, hr⟩ := lb_mem_pow hσ
      have e1 : V j + W j = (1 + (p : ℚ_[p]) ^ 2 * (j : ℚ_[p])) * Z +
          β * cj j * (r : ℚ_[p]) * ((p : ℚ_[p]) ^ K * ((d₀ : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
        have hr' : (σ : ℚ_[p]) = γ * σ' + r * (p : ℚ_[p]) ^ K := by
          have : σ = γ * σ' + r * (p : ℤ_[p]) ^ K := by rw [← hr]; ring
          rw [this]; push_cast; ring
        simp only [hV, hW, hZ, hr', ← hcjv]
        field_simp
        ring
      rw [← mul_assoc, ← he.1, e1, lb_e_add_int he]
      · ring
      · rw [norm_mul, norm_mul, norm_mul, hβ, hcj1, ← PadicInt.norm_def]
        have := lb_norm_div_le' d₀ n K c0 hn
        have h2 := PadicInt.norm_le_one r
        rw [one_mul, one_mul]
        exact mul_le_one₀ h2 (norm_nonneg _) this
    rw [Finset.sum_congr rfl (fun j _ => step3 j), ← Finset.mul_sum]
    have hZn : ‖(p : ℚ_[p]) ^ n * Z‖ ≤ 1 := by
      have : (p : ℚ_[p]) ^ n * Z = β * (σ' : ℚ_[p]) * (d₁ : ℚ_[p]) := by simp only [hZ]; field_simp
      rw [this, norm_mul, norm_mul, hβ, hσ'1q]; simpa using lb_norm_z d₁
    rw [lb_lin_sum he hD1 Z 2 n (by omega) hZn]
    have hZ2 : ‖(p : ℚ_[p]) ^ 2 * Z‖ = ‖(p : ℚ_[p]) ^ 2 * ((d₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n)‖ := by
      have : (p : ℚ_[p]) ^ 2 * Z = (β * (σ' : ℚ_[p])) * ((p : ℚ_[p]) ^ 2 * ((d₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
        simp only [hZ]; ring
      rw [this, norm_mul, norm_mul, hβ, hσ'1q]; ring
    simp only [hZ2, lb_norm_le_iff d₁ n 2 (show 2 ≤ n by omega)]
    by_cases c1 : ‖d₁‖ ≤ InvPrimePow₂ p (n - 2)
    · simp only [c1, if_true]
      obtain ⟨r', hr'⟩ := lb_mem_pow hσ'
      have e2 : Z = β * ((d₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n) + β * (r' : ℚ_[p]) * ((p : ℚ_[p]) ^ 2 * ((d₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
        have : (σ' : ℚ_[p]) = 1 + r' * (p : ℚ_[p]) ^ 2 := by
          have : σ' = 1 + r' * (p : ℤ_[p]) ^ 2 := by rw [← hr']; ring
          rw [this]; push_cast; ring
        simp only [hZ, this]; ring
      have e3 : e Z = e (β * ((d₁ : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
        rw [e2, lb_e_add_int he]
        rw [norm_mul, norm_mul, hβ, ← PadicInt.norm_def, one_mul]
        exact mul_le_one₀ (PadicInt.norm_le_one r') (norm_nonneg _) (lb_norm_div_le' d₁ n 2 c1 (by omega))
      rw [e3]; ring
    · simp only [c1, if_false]; ring
  · have : ∀ j : ℕ, e (V j) * (e (W j) * (if ‖d₀‖ ≤ InvPrimePow₂ p (n - K) then ((p ^ (n - K) : ℕ) : ℂ_[p]) else 0)) = 0 := by
      intro j; simp only [c0, if_false, mul_zero]
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    simp only [c0, false_and, if_false, mul_zero, Finset.sum_const_zero]

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
