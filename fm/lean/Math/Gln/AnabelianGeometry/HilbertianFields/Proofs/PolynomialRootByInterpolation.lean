import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.RationalRoots
open Polynomial IntermediateField

theorem exists_map_eq_of_values_mem_lagrange {E F : Type} [Field E] [Infinite E] [Field F] [Algebra E F] (Q : F[X])
    (hQ : ∀ a : E, ∃ b : E, algebraMap E F b = Q.eval (algebraMap E F a)) :
    ∃ P : E[X], P.map (algebraMap E F) = Q := by
  classical
  choose b hb using hQ
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq E (Q.natDegree + 1)
  have hinj : Set.InjOn (id : E → E) s := Function.injective_id.injOn
  refine ⟨Lagrange.interpolate s id b, ?_⟩
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun a => algebraMap E F a) s
    (algebraMap E F).injective.injOn ?_ ?_ ?_
  · rw [degree_map]; exact Lagrange.degree_interpolate_lt _ hinj
  · rw [hs]; exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · intro a ha
    have h1 := Lagrange.eval_interpolate_at_node b hinj ha
    rw [eval_map, eval₂_at_apply, ← hb a]
    exact congrArg _ h1

theorem aevalAeval_eq_eval_aeval_field {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (t x : Ω) (h : E[X][X]) :
    aevalAeval t x h = h.eval₂ (aeval t : E[X] →ₐ[E] Ω).toRingHom x := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rfl

theorem exists_isRoot_eq_aeval_of_mem_adjoin_transcendental {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (t x : Ω) (h : F[X][X])
    (ht : Transcendental F t) (hx : x ∈ adjoin F {t}) (hm : h.Monic)
    (h0 : h.eval₂ (aeval t : F[X] →ₐ[F] Ω).toRingHom x = 0) : ∃ Q : F[X], h.IsRoot Q ∧ x = aeval t Q := by
  have hinj : Function.Injective (aeval t : F[X] →ₐ[F] Ω).toRingHom := transcendental_iff_injective.1 ht
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff F x).1 hx
  let φ : FractionRing F[X] →+* Ω := IsFractionRing.lift hinj
  have hφ : ∀ p : F[X], φ (algebraMap _ _ p) = aeval t p := fun p => IsFractionRing.lift_algebraMap hinj p
  have hc : φ.comp (algebraMap F[X] (FractionRing F[X])) = (aeval t : F[X] →ₐ[F] Ω).toRingHom :=
    RingHom.ext hφ
  let z : FractionRing F[X] := algebraMap _ _ r / algebraMap _ _ s
  have hz : φ z = x := by rw [hrs]; simp only [z, map_div₀, hφ]
  have hi : IsIntegral F[X] z := by
    refine ⟨h, hm, φ.injective ?_⟩
    rw [hom_eval₂, hc, hz, h0, map_zero]
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hxQ : x = aeval t Q := by rw [← hz, ← hQ, hφ]
  refine ⟨Q, hinj ?_, hxQ⟩
  rw [map_zero, ← h0, hxQ, ← eval₂_at_apply]
  rfl

theorem exists_polynomial_root_of_mem_adjoin (E Ω : Type) [Field E] [Infinite E] [Field Ω] [Algebra E Ω] (E' : IntermediateField E Ω) (t x : Ω)
    (h : E[X][X]) (hc : ∀ z : Ω, IsAlgebraic E z → z ∈ Set.range (algebraMap E Ω)) (ht : Transcendental E' t)
    (hx : x ∈ adjoin E' {t}) (hm : h.Monic) (h0 : aevalAeval t x h = 0) :
    ∃ P : E[X], h.IsRoot P ∧ x = aeval t P := by
  let μ : E[X] →+* E'[X] := mapRingHom (algebraMap E E')
  have hμ : (aeval t : E'[X] →ₐ[E'] Ω).toRingHom.comp μ = (aeval t : E[X] →ₐ[E] Ω).toRingHom :=
    RingHom.ext fun p => aeval_map_algebraMap E' t p
  have h1 : (h.map μ).eval₂ (aeval t : E'[X] →ₐ[E'] Ω).toRingHom x = 0 := by
    rw [eval₂_map, hμ, ← aevalAeval_eq_eval_aeval_field, h0]
  obtain ⟨Q, hQ, hxQ⟩ := exists_isRoot_eq_aeval_of_mem_adjoin_transcendental t x (h.map μ) ht hx (hm.map μ) h1
  have hval : ∀ a : E, ∃ b : E, algebraMap E E' b = Q.eval (algebraMap E E' a) := by
    intro a
    have hcomp : (evalRingHom (algebraMap E E' a)).comp μ = (algebraMap E E').comp (evalRingHom a) :=
      RingHom.ext fun p => by
        simp only [μ, RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom, eval_map, eval₂_at_apply]
    have hi : IsIntegral E (Q.eval (algebraMap E E' a)) := by
      refine ⟨h.map (evalRingHom a), hm.map _, ?_⟩
      have h2 := congrArg (evalRingHom (algebraMap E E' a)) hQ.eq_zero
      rw [map_zero, eval_map, hom_eval₂, hcomp] at h2
      rw [eval₂_map]
      exact h2
    obtain ⟨b, hb⟩ := hc _ (hi.map (IsScalarTower.toAlgHom E E' Ω)).isAlgebraic
    refine ⟨b, (algebraMap E' Ω).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, hb]
    rfl
  obtain ⟨P, rfl⟩ := exists_map_eq_of_values_mem_lagrange Q hval
  refine ⟨P, ?_, by rw [hxQ, aeval_map_algebraMap]⟩
  refine map_injective (algebraMap E E') (algebraMap E E').injective ?_
  have h3 := hQ.eq_zero
  rw [eval_map] at h3
  have h4 : P.map (algebraMap E E') = μ P := rfl
  rw [h4, eval₂_at_apply] at h3
  rw [Polynomial.map_zero]
  exact h3

end HilbertianFields.HilbertianProofs.RationalRoots
