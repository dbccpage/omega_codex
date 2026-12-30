import Mathlib
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LtL_MC_E

variable {l : ℕ} [Fact l.Prime]

theorem conj (θ₀ : ℂ_[l]) (N : ℕ) (hN : 0 < N) (hθ : IsPrimitiveRoot θ₀ N) (x : ℂ_[l]) (hx : x ∈ ℚ_[l]⟮θ₀⟯)
    (ρ : ℂ_[l]) (hρ : aeval ρ (minpoly ℚ_[l] x) = 0) :
    ∃ φ : ℚ_[l]⟮θ₀⟯ →ₐ[ℚ_[l]] ℂ_[l], φ ⟨x, hx⟩ = ρ ∧ IsPrimitiveRoot (φ (AdjoinSimple.gen ℚ_[l] θ₀)) N := by
  have hint : IsIntegral ℚ_[l] θ₀ := ⟨X ^ N - C 1, monic_X_pow_sub_C 1 hN.ne', by simp [hθ.pow_eq_one]⟩
  have := adjoin.finiteDimensional hint
  have hK' : ∀ s : ℚ_[l]⟮θ₀⟯, IsIntegral ℚ_[l] s ∧ ((minpoly ℚ_[l] s).map (algebraMap ℚ_[l] ℂ_[l])).Splits :=
    fun s => ⟨.of_finite _ _, IsAlgClosed.splits _⟩
  have hy : aeval ρ (minpoly ℚ_[l] (⟨x, hx⟩ : ℚ_[l]⟮θ₀⟯)) = 0 := by rw [IntermediateField.minpoly_eq]; exact hρ
  obtain ⟨φ, hφ⟩ := exists_algHom_of_splits_of_aeval hK' hy
  refine ⟨φ, hφ, ?_⟩
  have hg : IsPrimitiveRoot (AdjoinSimple.gen ℚ_[l] θ₀) N :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap ℚ_[l]⟮θ₀⟯ ℂ_[l]) hθ (algebraMap ℚ_[l]⟮θ₀⟯ ℂ_[l]).injective
  exact hg.map_of_injective φ.injective

theorem ev_min (p : ℤ[X]) (x : ℂ_[l]) (hp : p.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] x) (ρ : ℂ_[l]) :
    aeval ρ (minpoly ℚ_[l] x) = eval₂ (Int.castRingHom ℂ_[l]) ρ p := by
  rw [← hp, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem ev_rat (g : ℤ[X]) (a : ℂ_[l]) :
    aeval a (g.map (Int.castRingHom ℚ)) = eval₂ (Int.castRingHom ℂ_[l]) a g := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem isPrimitiveRoot_of_aeval_minpoly (θ₀ : ℂ_[l]) (N : ℕ) (hN : 0 < N) (hθ : IsPrimitiveRoot θ₀ N) (η : ℂ_[l])
    (h : aeval η (minpoly ℚ_[l] θ₀) = 0) : IsPrimitiveRoot η N := by
  obtain ⟨φ, h1, h2⟩ := conj θ₀ N hN hθ θ₀ (mem_adjoin_simple_self _ _) η h
  rw [← h1]; exact h2

theorem isPrimitiveRoot_of_aeval_minpoly_add_inv (θ₀ : ℂ_[l]) (N : ℕ) (hN : 0 < N) (hθ : IsPrimitiveRoot θ₀ N) (η : ℂ_[l]) (hηN : η ^ N = 1)
    (h : aeval (η + η ^ (N - 1)) (minpoly ℚ_[l] (θ₀ + θ₀⁻¹)) = 0) : IsPrimitiveRoot η N := by
  have hx : θ₀ + θ₀⁻¹ ∈ ℚ_[l]⟮θ₀⟯ := add_mem (mem_adjoin_simple_self _ _) (inv_mem (mem_adjoin_simple_self _ _))
  obtain ⟨φ, h1, h2⟩ := conj θ₀ N hN hθ _ hx _ h
  have e1 : (⟨θ₀ + θ₀⁻¹, hx⟩ : ℚ_[l]⟮θ₀⟯) = AdjoinSimple.gen ℚ_[l] θ₀ + (AdjoinSimple.gen ℚ_[l] θ₀)⁻¹ := by
    apply Subtype.ext; simp
  rw [e1, map_add, map_inv₀] at h1
  set t := φ (AdjoinSimple.gen ℚ_[l] θ₀)
  have ht0 : t ≠ 0 := h2.ne_zero (by omega)
  have hη0 : η ≠ 0 := by
    rintro rfl; rw [zero_pow hN.ne'] at hηN; exact zero_ne_one hηN
  have hinv : η ^ (N - 1) * η = 1 := by rw [← pow_succ, Nat.sub_add_cancel hN, hηN]
  have key : (η - t) * (η - t⁻¹) = 0 := by
    have e2 : η * η ^ (N - 1) = 1 := by rw [mul_comm]; exact hinv
    have e3 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    linear_combination (-η) * h1 - e2 + e3
  rcases mul_eq_zero.1 key with k | k
  · rw [sub_eq_zero.1 k]; exact h2
  · rw [sub_eq_zero.1 k]; exact h2.inv

end PadicSections.G.LtL_MC_E
