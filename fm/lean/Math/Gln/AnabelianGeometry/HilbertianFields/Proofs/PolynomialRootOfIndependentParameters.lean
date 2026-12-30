import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial IntermediateField

theorem eval_map_aeval_eq_aevalAeval₂ {E F Ω : Type} [Field E] [Field F] [Field Ω] [Algebra E F] [Algebra F Ω] [Algebra E Ω] [IsScalarTower E F Ω]
    (s : F) (y : Ω) (h : E[X][X]) :
    eval₂ (algebraMap F Ω) y (h.map (aeval s : E[X] →ₐ[E] F).toRingHom) = aevalAeval (algebraMap F Ω s) y h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, eval₂_add, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y,
      aeval_algebraMap_apply]
    rfl

theorem polynomialRootOfIndependentParameters_of_rationalRoot (rat : HilbertianFields.RationalRootIsPolynomial) : HilbertianFields.PolynomialRootOfIndependentParameters := by
  intro E Ω J _ _ _ _ t j₀ Y x h hE ht hY hx hm h0
  let F := adjoin E (t '' {j | j ≠ j₀})
  let A := algebraicClosure F Ω
  have tr : Transcendental F (t j₀) :=
    IntermediateField.transcendental_adjoin_iff.2 (ht.transcendental_adjoin (s := {j | j ≠ j₀}) fun h => h rfl)
  have tA : Transcendental A (t j₀) := fun a => tr (isIntegral_trans (R := F) (A := A) _ a.isIntegral).isAlgebraic
  have mF : ∀ j, j ≠ j₀ → t j ∈ F := fun j hj => subset_adjoin _ _ ⟨j, hj, rfl⟩
  refine rat E Ω (A.restrictScalars E) (t j₀) x h hE tA ?_ hm h0
  have sub : ∀ z ∈ A, z ∈ adjoin (A.restrictScalars E) {t j₀} := fun z hz =>
    (adjoin (A.restrictScalars E) {t j₀}).algebraMap_mem ⟨z, hz⟩
  have : adjoin E (Set.range t ∪ Y) ≤ (adjoin (A.restrictScalars E) {t j₀}).restrictScalars E := by
    refine adjoin_le_iff.2 ?_
    rintro z (⟨j, rfl⟩ | hz)
    · by_cases hj : j = j₀
      · rw [hj]
        exact mem_adjoin_simple_self (A.restrictScalars E) (t j₀)
      · exact sub _ (A.algebraMap_mem ⟨t j, mF j hj⟩)
    · obtain ⟨j, hj, h', m', e'⟩ := hY z hz
      refine sub _ (mem_algebraicClosure_iff'.2 ⟨h'.map (aeval (⟨t j, mF j hj⟩ : F) : E[X] →ₐ[E] F).toRingHom, m'.map _, ?_⟩)
      rw [eval_map_aeval_eq_aevalAeval₂]
      exact e'
  exact this hx

end HilbertianFields.HilbertianProofs
