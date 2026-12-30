import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open MvPolynomial

theorem conjugate_combinations_algebraic_independent : HilbertianFields.ConjugateCombinationsAlgebraicIndependent := by
  classical
  intro K E Ω _ _ _ _ _ _ _ _ K' n b s hs
  have : FiniteDimensional K K' := Module.Finite.of_basis b
  have := Fintype.ofFinite (K' →ₐ[K] E)
  have li : LinearIndependent E fun (σ : K' →ₐ[K] E) (i : Fin n) => σ (b i) :=
    (linearIndependent_toLinearMap K K' E).map' (b.constr (M' := E) E).symm.toLinearMap (LinearEquiv.ker _)
  have cd : Fintype.card (K' →ₐ[K] E) = Module.finrank E (Fin n → E) := by
    rw [← Nat.card_eq_fintype_card, AlgHom.natCard_of_splits K K' E fun x => by
      rw [IntermediateField.minpoly_eq]; exact Normal.splits inferInstance _, Module.finrank_eq_card_basis b]
    simp
  have sp := li.span_eq_top_of_card_eq_finrank' cd
  have ex : ∀ {M : Type} [AddCommGroup M] [Module E M] (Λ : (Fin n → E) →ₗ[E] M) (v : Fin n → E),
      Λ v = ∑ i, v i • Λ (Pi.single i 1) := fun Λ v => by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨?_, fun i => ?_⟩
  · let B := Module.Basis.mk li sp.ge
    let Λ : (Fin n → E) →ₗ[E] MvPolynomial (K' →ₐ[K] E) E := B.constr E X
    have e1 : (aeval fun σ : K' →ₐ[K] E => ∑ i, σ (b i) • s i : MvPolynomial (K' →ₐ[K] E) E →ₐ[E] Ω) =
        (aeval s).comp (aeval fun σ : K' →ₐ[K] E => ∑ i, σ (b i) • (X i : MvPolynomial (Fin n) E)) := by
      refine algHom_ext fun σ => ?_
      simp only [AlgHom.comp_apply, aeval_X, map_sum, map_smul]
    have e2 : (aeval fun i => Λ (Pi.single i 1)).comp (aeval fun σ : K' →ₐ[K] E => ∑ i, σ (b i) • (X i : MvPolynomial (Fin n) E)) =
        AlgHom.id E _ := by
      refine algHom_ext fun σ => ?_
      simp only [AlgHom.comp_apply, aeval_X, map_sum, map_smul, AlgHom.id_apply]
      rw [← ex Λ fun i => σ (b i), ← Module.Basis.mk_apply li sp.ge σ]
      exact B.constr_basis E X σ
    rw [algebraicIndependent_iff_injective_aeval, e1, AlgHom.coe_comp]
    exact (algebraicIndependent_iff_injective_aeval.1 (hs.extendScalars E)).comp
      (Function.LeftInverse.injective (g := aeval fun i => Λ (Pi.single i 1)) fun p => congrArg (fun f => f p) e2)
  · have := Submodule.mem_map_of_mem (f := Fintype.linearCombination E s) (sp.ge (Submodule.mem_top (x := Pi.single i 1)))
    rw [Submodule.map_span, ← Set.range_comp, Fintype.linearCombination_apply_single, one_smul] at this
    exact this

end HilbertianFields.HilbertianProofs
