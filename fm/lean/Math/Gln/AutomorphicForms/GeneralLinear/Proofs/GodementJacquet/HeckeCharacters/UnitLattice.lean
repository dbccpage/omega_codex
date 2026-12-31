import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeCharacters.LatticePoints

open scoped BigOperators
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GenericDualLatticePoint

theorem main : St_hk0 := by
  intro k _ _ _
  classical
  let B : Module.Basis (Fin (NumberField.Units.rank k)) ℝ (logSpace k) :=
    (basisUnitLattice k).ofZLatticeBasis ℝ (unitLattice k)
  obtain ⟨s, hs0, hsinj, hsB⟩ := lattice_pt B
  let s' : InfinitePlace k → ℝ := fun w => if h : w = w₀ then 0 else s ⟨w, h⟩
  have s'inj : Function.Injective s' := by
    intro w v h
    by_cases hw : w = w₀ <;> by_cases hv : v = w₀
    · rw [hw, hv]
    · simp only [s', hw, hv, dite_true, dite_false] at h
      exact absurd h.symm (hs0 _)
    · simp only [s', hw, hv, dite_true, dite_false] at h
      exact absurd h (hs0 _)
    · simp only [s', hw, hv, dite_false] at h
      by_contra hne
      exact hsinj _ _ (fun e => hne (congrArg Subtype.val e)) h
  have mkinj : Function.Injective (fun τ : k →+* ℂ => InfinitePlace.mk τ) := by
    intro τ σ h
    rcases InfinitePlace.mk_eq_iff.1 h with h | h
    · exact h
    · have hr : ComplexEmbedding.IsReal τ := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
      rw [ComplexEmbedding.isReal_iff.1 hr] at h
      exact h
  have mkbij : Function.Bijective (fun τ : k →+* ℂ => InfinitePlace.mk τ) :=
    ⟨mkinj, fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩⟩
  refine ⟨fun τ => s' (InfinitePlace.mk τ), s'inj.comp mkinj, fun u => ?_⟩
  have h1 : ∑ τ : k →+* ℂ, s' (InfinitePlace.mk τ) * Real.log ‖τ ((u : 𝓞 k) : k)‖ =
      ∑ w : InfinitePlace k, s' w * Real.log (w ((u : 𝓞 k) : k)) :=
    mkbij.sum_comp (fun w => s' w * Real.log (w ((u : 𝓞 k) : k)))
  have hsum : ∑ τ : k →+* ℂ, s' (InfinitePlace.mk τ) * Real.log ‖τ ((u : 𝓞 k) : k)‖ =
      ∑ i, s i * logEmbedding k (Additive.ofMul u) i := by
    rw [h1, Fintype.sum_eq_add_sum_subtype_ne _ w₀]
    simp only [s', dite_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dif_neg w.2, logEmbedding_component, (IsTotallyReal.isReal w.1).mult_eq_one]
    simp
  obtain ⟨⟨ζ, e⟩, hu, -⟩ := exist_unique_eq_mul_prod k u
  have hlog : logEmbedding k (Additive.ofMul u) = ∑ j, e j • B j := by
    rw [hu, ofMul_mul, map_add, logEmbedding_eq_zero_iff.2 ζ.2, zero_add, ofMul_prod, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ofMul_zpow, map_zsmul, logEmbedding_fundSystem, Module.Basis.ofZLatticeBasis_apply]
  show ∃ n : ℤ, ∑ τ : k →+* ℂ, s' (InfinitePlace.mk τ) * Real.log ‖τ ((u : 𝓞 k) : k)‖ = 2 * Real.pi * n
  rw [hsum, hlog]
  exact dot_int s (fun j => B j) hsB e

end GeneralLinearForms.GodementJacquet.GenericDualLatticePoint
