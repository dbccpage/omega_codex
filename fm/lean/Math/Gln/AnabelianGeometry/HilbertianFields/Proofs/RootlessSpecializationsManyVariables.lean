import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open Polynomial

theorem ManyVariables.hasRootlessSpecializations_of_algEquiv {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) : HasRootlessSpecializations K R S :=
  fun H g g0 hH => ⟨e, fun z => g0 (e.injective (z.trans (map_zero e).symm)), fun h m x r => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (hH h m).2.2 y (IsRoot.of_map (f := (e : R →ₐ[K] S).toRingHom) r e.injective)⟩

theorem rootlessSpecializationsManyVariables_of_addVariable (gen : HilbertianFields.GenericUltrafilterExists) (trn : HilbertianFields.RootlessSpecializationsTransitive) (ext : HilbertianFields.RootlessSpecializationsAddVariable) : HilbertianFields.RootlessSpecializationsManyVariables := by
  intro K _ n1
  have inf : Infinite K := not_finite_iff_infinite.1 fun _ => by
    have := Fintype.ofFinite K
    obtain ⟨a, h, -⟩ := n1 ∅ (∏ a : K, (X - C a)) (Finset.prod_ne_zero_iff.2 fun a _ => X_sub_C_ne_zero a) (by simp)
    exact h (by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp))
  have one : HasRootlessSpecializations K K[X] K := fun H g g0 hH => by
    obtain ⟨a, h, h'⟩ := n1 H g g0 hH
    refine ⟨aeval a, by rwa [coe_aeval_eq_eval], fun f m x r => h' f m x ?_⟩
    have e : (aeval a : K[X] →ₐ[K] K).toRingHom = evalRingHom a := by ext <;> simp
    rw [e] at r
    exact (map_evalRingHom_eval a x f).symm.trans r
  refine ⟨inf, fun r => ?_⟩
  induction r with
  | zero => exact ManyVariables.hasRootlessSpecializations_of_algEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0))
  | succ r ih =>
    obtain ⟨U, hU⟩ := gen K _ ih
    exact trn K _ (MvPolynomial (Fin r) K)[X] K (ManyVariables.hasRootlessSpecializations_of_algEquiv (MvPolynomial.finSuccEquiv K r)) (trn K _ K[X] K (ext K _ U hU) one)

end HilbertianFields.HilbertianProofs
