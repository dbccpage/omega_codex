import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open scoped Classical

private def graphBoundaryFunctional {V E : Type} [Fintype E] (s t : E → V) (l : E → ℚ) : V ⊕ E → ((E → ℚ) × (V → ℚ)) →ₗ[ℚ] ℚ
  | .inl v =>
    { toFun := fun x => ∑ e with t e = v, x.1 e - ∑ e with s e = v, x.1 e
      map_add' := fun x y => by
        simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum] }
  | .inr e =>
    { toFun := fun x => x.2 (t e) - x.2 (s e) - x.1 e * l e
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private theorem sum_mul_sum_fiber_eq_sum_edges {V E : Type} [Fintype V] [Fintype E] (t : E → V) (a : E → ℚ) (ψ : V → ℚ) :
    ∑ v, ψ v * ∑ e with t e = v, a e = ∑ e, a e * ψ (t e) := by
  rw [← Finset.sum_fiberwise Finset.univ t fun e => a e * ψ (t e)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.1 he).2, mul_comm]

private theorem harmonic_cochain_eq_zero_of_gradient {V E : Type} [Fintype V] [Fintype E] (s t : E → V) (l : E → ℚ) (hl : ∀ e, 0 < l e)
    (a : E → ℚ) (ψ : V → ℚ) (h1 : ∀ v, ∑ e with t e = v, a e - ∑ e with s e = v, a e = 0)
    (h2 : ∀ e, ψ (t e) - ψ (s e) - a e * l e = 0) (e : E) : a e = 0 := by
  have h3 : ∑ e, a e ^ 2 * l e = 0 := by
    have h4 : ∑ v, ψ v * (∑ e with t e = v, a e - ∑ e with s e = v, a e) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [h1, mul_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_sum_fiber_eq_sum_edges] at h4
    rw [← h4, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    linear_combination (-a e) * h2 e
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (sq_nonneg (a e)) (hl e).le).1 h3 e (Finset.mem_univ e)
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h5).resolve_right (hl e).ne')

theorem harmonicCochains_holds : HarmonicModulo := by
  intro V E _ _ s t l hl
  have key : ∀ e : E, ∃ k : V ⊕ E → ℚ, ∀ x : (E → ℚ) × (V → ℚ), x.1 e = ∑ i, k i * graphBoundaryFunctional s t l i x := by
    intro e
    have h := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := graphBoundaryFunctional s t l)
      (K := (LinearMap.proj e).comp (LinearMap.fst ℚ (E → ℚ) (V → ℚ))) (fun x hx => by
        rw [Submodule.mem_iInf] at hx
        exact harmonic_cochain_eq_zero_of_gradient s t l hl x.1 x.2 (fun v => hx (.inl v)) (fun e => hx (.inr e)) e)
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
    refine ⟨k, fun x => ?_⟩
    have := LinearMap.congr_fun hk x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.proj_apply] using this.symm
  choose k hk using key
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (S := ℚ)
    fun p : E × (V ⊕ E) => k p.1 p.2
  choose n hn using hc
  refine ⟨c, nonZeroDivisors.coe_ne_zero c, fun q a ψ h1 h2 e => ?_⟩
  have hm : ∀ i, ∃ m : ℤ, graphBoundaryFunctional s t l i (fun e => (a e : ℚ), ψ) = q * m := by
    rintro (v | e)
    · obtain ⟨m, hm⟩ := h1 v
      refine ⟨m, ?_⟩
      have := congrArg (Int.cast : ℤ → ℚ) hm
      push_cast at this
      exact this
    · exact h2 e
  choose m hm using hm
  refine ⟨∑ i, n (e, i) * m i, ?_⟩
  have h := hk e (fun e => (a e : ℚ), ψ)
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only at h
  rw [h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : ((n (e, i) : ℤ) : ℚ) = ((c : ℤ) : ℚ) * k e i := by
    have := hn (e, i)
    simpa only [eq_intCast, zsmul_eq_mul] using this
  rw [hm, h3]; ring
end ProPGrothendieck.CurveFamilyReduction
