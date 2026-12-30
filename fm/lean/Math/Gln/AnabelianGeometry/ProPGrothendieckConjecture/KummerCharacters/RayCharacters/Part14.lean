import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles

theorem mk_comb {G : Type} [Group G] [Fintype G] (c : G) (hc : c * c = 1) (l : G → ℝ) (h1 : ∀ g, l (g * c) = l g)
    (h2 : ∀ g, g ≠ 1 → g ≠ c → l g < 0) (h3 : ∑ g, l g = 0) (a : G → ℤ) :
    (∀ h, ∑ g, (a g : ℝ) * l (h * g) = 0) ↔ ∃ k, ∀ g, a g + a (g * c) = k := by
  have hs : ∀ h, ∑ g, l (h * g) = 0 := fun h => by
    rw [← h3]; exact Equiv.sum_comp (Equiv.mulLeft h) l
  have hb : ∀ h, ∑ g, ((a g + a (g * c) : ℤ) : ℝ) * l (h * g) = 2 * ∑ g, (a g : ℝ) * l (h * g) := fun h => by
    have : ∑ g, (a (g * c) : ℝ) * l (h * g) = ∑ g, (a g : ℝ) * l (h * g) := by
      rw [← Equiv.sum_comp (Equiv.mulRight c) fun g => (a g : ℝ) * l (h * g)]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Equiv.coe_mulRight, ← mul_assoc, h1]
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, this]; ring
  constructor
  · intro H
    obtain ⟨g₀, -, hm⟩ := Finset.exists_max_image Finset.univ (fun g => a g + a (g * c)) ⟨1, Finset.mem_univ _⟩
    refine ⟨a g₀ + a (g₀ * c), fun g => ?_⟩
    have key : ∀ x, g₀⁻¹ * x = 1 ∨ g₀⁻¹ * x = c → a x + a (x * c) = a g₀ + a (g₀ * c) := by
      rintro x (hx | hx)
      · rw [inv_mul_eq_one.mp hx]
      · rw [inv_mul_eq_iff_eq_mul.mp hx, mul_assoc, hc, mul_one, add_comm]
    have hz : ∑ x, (((a x + a (x * c) : ℤ) : ℝ) - ((a g₀ + a (g₀ * c) : ℤ) : ℝ)) * l (g₀⁻¹ * x) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, hb, H, ← Finset.mul_sum, hs]; ring
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hz
    · by_contra hne
      have hn : ¬ (g₀⁻¹ * g = 1 ∨ g₀⁻¹ * g = c) := fun h => hne (key g h)
      rw [not_or] at hn
      rcases mul_eq_zero.mp (hz g (Finset.mem_univ _)) with h | h
      · exact hne (by exact_mod_cast sub_eq_zero.mp h)
      · exact (h2 _ hn.1 hn.2).ne h
    · intro x _
      by_cases hn : g₀⁻¹ * x = 1 ∨ g₀⁻¹ * x = c
      · rw [key x hn, sub_self, zero_mul]
      · rw [not_or] at hn
        refine mul_nonneg_of_nonpos_of_nonpos ?_ (h2 _ hn.1 hn.2).le
        rw [sub_nonpos]; exact_mod_cast hm x (Finset.mem_univ _)
  · rintro ⟨k, hk⟩ h
    have := hb h
    simp only [hk, ← Finset.mul_sum, hs] at this
    linarith

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

theorem mk_emb (φ ψ : F →+* ℂ) : ∃ h : F ≃ₐ[ℚ] F, ∀ x, ψ x = φ (h x) := by
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ ψ (Subsingleton.elim _ _)
  exact ⟨σ.symm, fun x => by rw [← hσ]; rfl⟩

theorem mk_sum (φ : F →+* ℂ) (u : (𝓞 F)ˣ) : ∑ g : F ≃ₐ[ℚ] F, Real.log ‖φ (g ((u : 𝓞 F) : F))‖ = 0 := by
  have h0 : ((u : 𝓞 F) : F) ≠ 0 := Units.coe_ne_zero u
  rw [← Real.log_prod (fun g _ => by simpa using h0), ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  have := Units.norm F u
  rw [eq_ratCast, map_ratCast, Complex.norm_ratCast, ← Rat.cast_abs, this]; simp

theorem mk_fin (φ : F →+* ℂ) (u : (𝓞 F)ˣ) (a : (F ≃ₐ[ℚ] F) → ℤ) :
    IsOfFinOrder (∏ g : F ≃ₐ[ℚ] F, g ((u : 𝓞 F) : F) ^ a g) ↔
      ∀ h : F ≃ₐ[ℚ] F, ∑ g, (a g : ℝ) * Real.log ‖φ ((h * g) ((u : 𝓞 F) : F))‖ = 0 := by
  have h0 : ((u : 𝓞 F) : F) ≠ 0 := Units.coe_ne_zero u
  set x := ∏ g : F ≃ₐ[ℚ] F, g ((u : 𝓞 F) : F) ^ a g with hx
  have hx0 : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => zpow_ne_zero _ (by simpa using h0)
  have hl : ∀ h : F ≃ₐ[ℚ] F, ∑ g, (a g : ℝ) * Real.log ‖φ ((h * g) ((u : 𝓞 F) : F))‖ = Real.log ‖φ (h x)‖ := fun h => by
    rw [hx, map_prod, map_prod, norm_prod, Real.log_prod (fun g _ => by simpa using zpow_ne_zero _ (by simpa using h0))]
    simp only [map_zpow₀, norm_zpow, Real.log_zpow, AlgEquiv.mul_apply]
  simp only [hl]
  constructor
  · intro H h
    have : IsOfFinOrder (φ (h x)) := (φ.toMonoidHom.comp (h : F →* F)).isOfFinOrder H
    rw [this.norm_eq_one, Real.log_one]
  · intro H
    have hi : IsIntegral ℤ x := by
      refine IsIntegral.prod _ fun g _ => ?_
      rw [← map_zpow₀, ← Units.coe_zpow]
      exact (RingOfIntegers.isIntegral_coe _).map (g.toRingHom.toIntAlgHom)
    obtain ⟨n, hn, h1⟩ := Embeddings.pow_eq_one_of_norm_eq_one F ℂ hi fun ψ => by
      obtain ⟨h, hh⟩ := mk_emb φ ψ
      rw [hh]
      exact Real.eq_one_of_pos_of_log_eq_zero (by simpa using hx0) (H h)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h1⟩

theorem minkowskiUnitExists_holds : MinkowskiUnitExists := by
  rintro F _ _ _ c ⟨φ, hφ⟩
  have hc : c * c = 1 := AlgEquiv.ext fun x => φ.injective (by simp [hφ])
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit F (InfinitePlace.mk φ)
  have hneg : ∀ g : F ≃ₐ[ℚ] F, g ≠ 1 → g ≠ c → Real.log ‖φ (g ((u : 𝓞 F) : F))‖ < 0 := fun g g1 gc => by
    refine hu (InfinitePlace.mk (φ.comp (g : F →+* F))) fun h => ?_
    rcases InfinitePlace.mk_eq_iff.mp h with h | h
    · exact g1 (AlgEquiv.ext fun x => φ.injective (RingHom.congr_fun h x))
    · refine gc (AlgEquiv.ext fun x => φ.injective ?_)
      have : starRingEnd ℂ (φ (g x)) = φ x := RingHom.congr_fun h x
      rw [hφ, ← this, Complex.conj_conj]
  let v : (𝓞 F)ˣ := Units.map (RingOfIntegers.mapRingHom (c : F →+* F)).toMonoidHom u
  have hv : (((u * v : (𝓞 F)ˣ) : 𝓞 F) : F) = ((u : 𝓞 F) : F) * c ((u : 𝓞 F) : F) := rfl
  have h0 : ((u : 𝓞 F) : F) ≠ 0 := Units.coe_ne_zero u
  refine ⟨u * v, fun a => (mk_fin φ _ a).trans (mk_comb c hc (fun g => Real.log ‖φ (g (((u * v : (𝓞 F)ˣ) : 𝓞 F) : F))‖) (fun g => ?_) (fun g g1 gc => ?_) (mk_sum φ _) a)⟩
  · have : c (c ((u : 𝓞 F) : F)) = ((u : 𝓞 F) : F) := by rw [← AlgEquiv.mul_apply, hc]; rfl
    simp only [hv, AlgEquiv.mul_apply, map_mul c, this, mul_comm]
  · simp only [hv, map_mul, norm_mul]
    rw [Real.log_mul (by simpa using h0) (by simpa using h0)]
    refine add_neg (hneg g g1 gc) (hneg (g * c) (fun h => gc ?_) fun h => g1 ?_)
    · rw [← mul_one g, ← hc, ← mul_assoc, h, one_mul]
    · simpa using h
end ProPGrothendieck.KummerCharacters₂.E
