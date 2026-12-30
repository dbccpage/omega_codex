import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Part05

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField

private theorem conjugationSum_key {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (m : (K ≃ₐ[ℚ] K) → ℤ)
    (h : ∀ ε : (𝓞 K)ˣ, IsOfFinOrder (∏ g : K ≃ₐ[ℚ] K, g ((ε : 𝓞 K) : K) ^ m g)) (c : K ≃ₐ[ℚ] K) (hc : IsComplexConjugationMap c) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℤ) * (m 1 + m c) = 2 * ∑ g, m g := by
  obtain ⟨φ, hφ⟩ := hc
  have cc : c * c = 1 := AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ]; simp)
  obtain ⟨g₁, -, h₁⟩ := Finset.exists_max_image Finset.univ (fun g => m g + m (c * g)) Finset.univ_nonempty
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K (InfinitePlace.mk (φ.comp (g₁ : K →+* K)))
  let l : (K ≃ₐ[ℚ] K) → ℝ := fun g => Real.log ‖φ (g ((u : 𝓞 K) : K))‖
  have h0 : ∀ g : K ≃ₐ[ℚ] K, ‖φ (g ((u : 𝓞 K) : K))‖ ≠ 0 := fun g => by simp
  have a1 : ∑ g, (m g : ℝ) * l g = 0 := by
    have := congrArg Real.log (φ.toMonoidHom.isOfFinOrder (h u)).norm_eq_one
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_prod, map_zpow₀, norm_prod, norm_zpow] at this
    rw [Real.log_prod fun g _ => zpow_ne_zero _ (h0 g)] at this
    simpa only [Real.log_zpow, Real.log_one] using this
  have a2 : ∑ g, (m (c * g) : ℝ) * l g = 0 := by
    rw [← a1]
    exact Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun g => by simp only [l, Equiv.coe_mulLeft, AlgEquiv.mul_apply, hφ, Complex.norm_conj]
  have a3 : ∑ g, l g = 0 := by
    rw [← Real.log_prod fun g _ => h0 g, ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast, Complex.norm_ratCast,
      ← Rat.cast_abs, Units.norm K u]
    simp
  have a4 : ∀ g, m g + m (c * g) = m g₁ + m (c * g₁) ∨ l g < 0 := fun g => by
    refine or_iff_not_imp_left.2 fun e => hu (InfinitePlace.mk (φ.comp (g : K →+* K))) fun e' => e ?_
    rcases InfinitePlace.mk_eq_iff.1 e' with e' | e'
    · rw [show g = g₁ from AlgEquiv.ext fun z => φ.injective (RingHom.congr_fun e' z)]
    · rw [← show c * g = g₁ from AlgEquiv.ext fun z => φ.injective ((hφ _).trans (RingHom.congr_fun e' z)), ← mul_assoc, cc, one_mul, add_comm]
  have a5 : ∑ g, ((m g + m (c * g) - (m g₁ + m (c * g₁)) : ℤ) : ℝ) * l g = 0 := by
    push_cast
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, a1, a2, ← Finset.mul_sum, a3]
    simp
  have a6 : ∀ g, m g + m (c * g) = m g₁ + m (c * g₁) := fun g => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => by
      rcases a4 g with e | e
      · simp [e]
      · exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast sub_nonpos.2 (h₁ g (Finset.mem_univ _))) e.le).1 a5 g (Finset.mem_univ _)
    refine (a4 g).elim id fun e => sub_eq_zero.1 ?_
    exact_mod_cast (mul_eq_zero.1 this).resolve_right e.ne
  have a7 := a6 1
  rw [mul_one] at a7
  rw [two_mul, a7]
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.mulLeft c)]
  rw [← Finset.sum_add_distrib]
  simp [a6]

theorem unit_type_purity : UnitTypePurity := by
  intro K L _ _ _ _ _ n h
  refine ⟨2 * (∑ τ, n τ) / Fintype.card (K ≃ₐ[ℚ] K), fun τ c hc => Int.eq_ediv_of_mul_eq_right (by simp) ?_⟩
  have hb : Function.Bijective fun g : K ≃ₐ[ℚ] K => τ.comp (g : K →+* K) :=
    ⟨fun g g' e => AlgEquiv.ext fun z => τ.injective (RingHom.congr_fun e z), fun τ' => (exists_algEquiv_eq_comp_of_normal₂ τ τ').imp fun _ e => e.symm⟩
  rw [← hb.sum_comp]
  refine conjugationSum_key (fun g => n (τ.comp (g : K →+* K))) (fun ε => ?_) c hc
  have := h ε
  rw [← hb.prod_comp] at this
  refine (Function.Injective.isOfFinOrder_iff (f := τ.toMonoidHom) τ.injective).1 ?_
  simpa using this
end ProPGrothendieck.MeasureValuedCocycles
