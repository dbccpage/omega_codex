import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.Hilbert90

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
open Polynomial AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem exists_inertia_fixing_root_quotient {n : ℕ} {y : Fin n → K} {M : ℕ+} {ζ : Ω} {χ : (Ω ≃ₐ[RatFunc K] Ω) → ZMod (M : ℕ)}
    {r : Fin n → Ω} {ν : Fin n → (Ω ≃ₐ[RatFunc K] Ω)} {O : Fin n → ValuationSubring Ω}
    (hy : Function.Injective y) (hζ : IsPrimitiveRoot ζ (M : ℕ))
    (hu : ∀ (O' : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K O' a → (∀ c : Fin n, a ≠ algebraMap K Ω (y c)) →
      ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O' γ → χ γ = 0)
    (hc : ∀ c : Fin n, IsPlaceOverPoint K (O c) (algebraMap K Ω (y c)) ∧ Ine K (O c) (ν c) ∧
      r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) ∧ ν c (r c) = ζ * r c)
    {b : Ω} (hb : ∀ σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω, σ b = ζ ^ (χ (iota K Ω σ)).val * b) (a : AA K Ω) :
    ∃ (O' : ValuationSubring Ω) (γ : Ω ≃ₐ[RatFunc K] Ω) (s : Ω), IsPlaceOverPoint K O' (algebraMap (AA K Ω) Ω a) ∧
      Ine K O' γ ∧ s ^ (M : ℕ) = tt K Ω - algebraMap (AA K Ω) Ω a ∧ γ s = ζ * s ∧
      γ (b / ∏ c : Fin n, r c ^ (χ (ν c)).val) = b / ∏ c : Fin n, r c ^ (χ (ν c)).val := by
  classical
  have hbG : ∀ γ ∈ Geo K Ω, γ b = ζ ^ (χ γ).val * b := fun γ hγ ↦ by
    have e := hb (kap γ hγ)
    rw [ge_iota_kap] at e
    exact e
  by_cases h : ∃ c, algebraMap (AA K Ω) Ω a = algebraMap K Ω (y c)
  · obtain ⟨c, hac⟩ := h
    obtain ⟨hO, hν, hr, hνr⟩ := hc c
    refine ⟨O c, ν c, r c, by rw [hac]; exact hO, hν, by rw [hr, hac], hνr, ?_⟩
    have hfix : ∀ d, ν c (r d) ^ (χ (ν d)).val =
        (if d = c then ζ ^ (χ (ν d)).val else 1) * r d ^ (χ (ν d)).val := by
      intro d
      split_ifs with hd
      · subst hd; rw [hνr, mul_pow]
      · rw [inertia_fixes_roots_X_sub_of_ne hO (fun e ↦ hd (hy ((algebraMap K Ω).injective e)).symm) hν (hc d).2.2.1, one_mul]
    have hB : ν c (∏ d, r d ^ (χ (ν d)).val) = ζ ^ (χ (ν c)).val * ∏ d, r d ^ (χ (ν d)).val := by
      rw [map_prod]
      simp_rw [map_pow, hfix]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ c)]
    rw [map_div₀, hbG _ hν.1, hB, mul_div_mul_left _ _ (pow_ne_zero _ (hζ.ne_zero M.ne_zero))]
  · push Not at h
    obtain ⟨O', hO'⟩ := exists_isPlaceOverPoint a
    obtain ⟨a', ha', hne, -, hu'⟩ := ge_at hO'
    obtain ⟨σ, hσO, hσr⟩ := exists_stabiliser_root_eq_mul_primitiveRoot hO'.2.1 hne hu' M.pos hζ
    set γ := iota K Ω σ
    have hγ : Ine K O' γ := ⟨ge_iota_geo σ, hσO⟩
    have : IsAlgClosed Ω := isAlgClosed_of_isAlgClosure_ratFunc K Ω
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (tt K Ω - algebraMap (AA K Ω) Ω a) M.pos
    refine ⟨O', γ, s, hO', hγ, hs, hσr s (by rw [algebraMap_xm_eq_X_sub, ha']; exact hs), ?_⟩
    have h0 : χ γ = 0 := hu O' _ hO' h γ hγ
    have hB : γ (∏ d, r d ^ (χ (ν d)).val) = ∏ d, r d ^ (χ (ν d)).val := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun d _ ↦ by rw [map_pow, inertia_fixes_roots_X_sub_of_ne hO' (h d) hγ (hc d).2.2.1]
    rw [map_div₀, hbG _ hγ.1, hB, h0, ZMod.val_zero, pow_zero, one_mul]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
