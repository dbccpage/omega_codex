import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

theorem c3_word {I : Type} (a : I) (w : FreeMonoid I) :
    (∃ k : ℕ, w = .of a ^ k) ∨ ∃ (k : ℕ) (b : I) (v : FreeMonoid I), b ≠ a ∧ w = .of a ^ k * (.of b * v) := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact .inl ⟨0, by simp⟩
  | of_mul b v ih =>
    by_cases h : b = a
    · subst h
      rcases ih with ⟨k, rfl⟩ | ⟨k, c, u, hc, rfl⟩
      · exact .inl ⟨k + 1, by rw [pow_succ']⟩
      · exact .inr ⟨k + 1, c, u, hc, by rw [pow_succ', mul_assoc]⟩
    · exact .inr ⟨0, b, v, h, by simp⟩

theorem c3_coef {K I : Type} [Field K] (a : I) (x : MonoidAlgebra K (FreeMonoid I))
    (h : x * .single (.of a) 1 = .single (.of a) 1 * x) (b : I) (hb : b ≠ a) (k : ℕ) (v : FreeMonoid I) :
    x.coeff (.of a ^ k * (.of b * v)) = 0 := by
  induction k generalizing v with
  | zero =>
    have := congrArg (fun t => t.coeff (FreeMonoid.of a ^ 0 * (.of b * v) * .of a)) h
    simp only [MonoidAlgebra.coeff_mul_single_mul, mul_one] at this
    rw [this]
    refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ fun d hd => hb ?_
    have := congrArg (fun t => (FreeMonoid.toList t).head?) hd
    simpa using this.symm
  | succ k ih =>
    have := congrArg (fun t => t.coeff (FreeMonoid.of a ^ (k + 1) * (.of b * v) * .of a)) h
    simp only [MonoidAlgebra.coeff_mul_single_mul, mul_one] at this
    rw [this, pow_succ', mul_assoc, mul_assoc, MonoidAlgebra.coeff_single_mul_mul, one_mul, mul_assoc]
    exact ih _

theorem eq_zero_of_commute_generator_of_forall_algHom {K I : Type} [Field K] [Infinite K] (a : I) (x : FreeAlgebra K I)
    (h : x * FreeAlgebra.ι K a = FreeAlgebra.ι K a * x) (hφ : ∀ φ : FreeAlgebra K I →ₐ[K] K, φ x = 0) : x = 0 := by
  classical
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := I)
  have ea : e (FreeAlgebra.ι K a) = .single (.of a) 1 := by
    simp [e, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  have h1 := congrArg e h
  rw [map_mul, map_mul, ea] at h1
  let r : FreeAlgebra K I →ₐ[K] Polynomial K := FreeAlgebra.lift K fun _ => Polynomial.X
  have hr : r x = 0 := Polynomial.funext fun t => by
    simpa using hφ ((Polynomial.aeval t).comp r)
  have key : ∀ y ∈ Submodule.span K (MonoidAlgebra.of K (FreeMonoid I) '' (e x).coeff.support),
      Polynomial.aeval (FreeAlgebra.ι K a) (r (e.symm y)) = e.symm y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      rcases c3_word a w with ⟨k, rfl⟩ | ⟨k, c, u, hc, rfl⟩
      · have : e.symm (MonoidAlgebra.of K (FreeMonoid I) (.of a)) = FreeAlgebra.ι K a := by
          rw [AlgEquiv.symm_apply_eq, ea]; rfl
        rw [map_pow, map_pow, this]; simp [r]
      · exact absurd (c3_coef a _ h1 c hc k u) (by simpa using hw)
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul c y _ hy => simp only [map_smul, hy]
  have := key _ (MonoidAlgebra.mem_span_support_coeff _)
  rw [AlgEquiv.symm_apply_apply, hr, map_zero] at this
  exact this.symm
end ProPGrothendieck.SurfaceGroupOuterActions.A
