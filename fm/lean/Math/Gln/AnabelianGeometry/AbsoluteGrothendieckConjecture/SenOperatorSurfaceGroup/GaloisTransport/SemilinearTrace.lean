import Mathlib

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport

theorem trace_conj_semilinear_bijection {K W W' : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [AddCommGroup W'] [Module K W'] (g gi : K →+* K)
    (hg : ∀ a, g (gi a) = a) (hgi : ∀ a, gi (g a) = a)
    (S : W →+ W') (S' : W' →+ W) (hSS' : ∀ w, S (S' w) = w) (hS'S : ∀ v, S' (S v) = v)
    (hS : ∀ (a : K) v, S (a • v) = g a • S v)
    (A : Module.End K W) (A' : Module.End K W') (hA : ∀ w, A' w = S (A (S' w))) :
    FiniteDimensional K W' ∧ LinearMap.trace K W' A' = g (LinearMap.trace K W A) := by
  classical
  set b := Module.finBasis K W with hb
  have hS' : ∀ (a : K) w, S' (a • w) = gi a • S' w := by
    intro a w
    have : S (S' (a • w)) = S (gi a • S' w) := by rw [hSS', hS, hg, hSS']
    rw [← hS'S (S' (a • w)), this, hS'S]
  let e : W' ≃ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun w i => g (b.repr (S' w) i)
      invFun := fun c => S (∑ i, gi (c i) • b i)
      map_add' := by
        intro x y; ext i
        simp only [map_add, Finsupp.add_apply, Pi.add_apply]
      map_smul' := by
        intro a x; ext i
        simp only [hS', map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hg, Pi.smul_apply,
          RingHom.id_apply]
      left_inv := by
        intro w
        simp only [hgi]
        rw [b.sum_repr, hSS']
      right_inv := by
        intro c; ext i
        simp only [hS'S, b.repr_sum_self, hg] }
  let b' : Module.Basis (Fin (Module.finrank K W)) K W' := Module.Basis.ofEquivFun e
  haveI : FiniteDimensional K W' := Module.Finite.of_basis b'
  refine ⟨inferInstance, ?_⟩
  have hrep : ∀ w i, b'.repr w i = g (b.repr (S' w) i) := fun w i => rfl
  have hb' : ∀ i, S' (b' i) = b i := by
    intro i
    apply b.repr.injective
    ext k
    have h1 := congrArg (fun f => f k) (b'.repr_self i)
    simp only [hrep] at h1
    have h2 := congrArg gi h1
    rw [hgi] at h2
    rw [h2, b.repr_self]
    by_cases hik : i = k
    · subst hik; simp
    · simp [Finsupp.single_apply, hik]
  rw [LinearMap.trace_eq_matrix_trace K b', LinearMap.trace_eq_matrix_trace K b, Matrix.trace,
    Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, hrep, hA, hS'S, hb']

end AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
