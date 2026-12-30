import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.Statement

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi)

theorem actsAsResiduePow_conj {K A Ω : Type} [Field K] [Field A] [Algebra K A] [NormedField Ω] {q : ℕ} {j : A →+* Ω}
    {σ : A ≃ₐ[K] A} (γ : A ≃ₐ[K] A) (h : actsAsResiduePow q j σ) :
    actsAsResiduePow q (j.comp (γ⁻¹ : A ≃ₐ[K] A).toRingEquiv.toRingHom) (γ * σ * γ⁻¹ : A ≃ₐ[K] A) := by
  intro c hc
  have h1 := h (γ⁻¹ c) hc
  have h2 : γ⁻¹ ((γ * σ * γ⁻¹) c - c ^ q) = σ (γ⁻¹ c) - (γ⁻¹ c) ^ q := by
    rw [map_sub, map_pow, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
    congr 2
    group
  change ‖j (γ⁻¹ ((γ * σ * γ⁻¹) c - c ^ q))‖ < 1
  rw [h2]; exact h1

theorem frobenius_power_conjugation : ConjugationStatement := fun _ _ _ _ _ _ γ _ h => ⟨_, actsAsResiduePow_conj γ h⟩

theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt₇ {Ω : Type} [NormedField Ω] [IsUltrametricDist Ω] {x : Ω} {m : ℕ} (hm : ‖(m : Ω)‖ = 1)
    (hx : x ^ m = 1) (h0 : ‖x‖ ≤ 1) (h : ‖x - 1‖ < 1) : x = 1 := by
  by_contra hne
  have h1 : ∀ i : ℕ, ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : x ^ (i + 1) - 1 = x * (x ^ i - 1) + (x - 1) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h0).trans ih
  have h2 : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, x ^ i - n‖ ≤ ‖x - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∑ i ∈ Finset.range (n + 1), x ^ i - (n + 1 : ℕ) = (∑ i ∈ Finset.range n, x ^ i - n) + (x ^ n - 1) := by
        rw [Finset.sum_range_succ]; push_cast; ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (h1 n))
  have h3 : ∑ i ∈ Finset.range m, x ^ i = 0 := by
    have h4 := geom_sum_mul x m
    rw [hx, sub_self] at h4
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 hne)
  have h5 := h2 m
  rw [h3, zero_sub, norm_neg, hm] at h5
  exact absurd h (not_lt.2 h5)

theorem padicAlgCl_norm_natCast_of_not_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} (h : ¬ p ∣ m) : ‖(m : PadicAlgCl p)‖ = 1 := by
  have h1 : ‖(m : PadicAlgCl p)‖ = ‖(m : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  rw [h1]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem galois_root : RootStatement := by
  intro k _ p _ j σ q m h hm ζ hζ
  have m0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
  have n1 : ∀ y : Kb k, y ^ m = 1 → ‖j y‖ = 1 := fun y hy => by
    have h1 : ‖j y‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, hy, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) m0).1 h1
  have a1 : (σ ζ) ^ m = 1 := by rw [← map_pow, hζ, map_one]
  have a2 : (ζ ^ q) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have b0 : ζ ^ q ≠ 0 := fun h0 => by rw [h0, zero_pow m0] at a2; exact zero_ne_one a2
  have a3 : (σ ζ / ζ ^ q) ^ m = 1 := by rw [div_pow, a1, a2, div_one]
  have h1 := h ζ (n1 ζ hζ).le
  have h2 : j (σ ζ / ζ ^ q) = 1 := by
    refine eq_one_of_pow_eq_one_of_norm_sub_one_lt₇ (padicAlgCl_norm_natCast_of_not_dvd hm) (by rw [← map_pow, a3, map_one]) (n1 _ a3).le ?_
    have e : j (σ ζ / ζ ^ q) - 1 = j (σ ζ - ζ ^ q) / j (ζ ^ q) := by
      rw [← map_div₀, sub_div, div_self b0, map_sub, map_one]
    rw [e, norm_div, n1 _ a2, div_one]; exact h1
  have h3 : σ ζ / ζ ^ q = 1 := j.injective (by rw [h2, map_one])
  exact (div_eq_one_iff_eq b0).1 h3

end AbsoluteGrothendieck.FrobeniusInertiaGalois
