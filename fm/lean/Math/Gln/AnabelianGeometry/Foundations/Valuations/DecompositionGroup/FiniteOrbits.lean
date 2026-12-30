import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.GeometricAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR Polynomial

section
variable {k' : Type} [Field k'] {M : Type} [Field M] [Algebra (RatFunc k') M]

def CoordinateSubfield (k' M : Type) [Field k'] [Field M] [Algebra (RatFunc k') M] : Subfield M :=
  Subfield.closure {algebraMap (RatFunc k') M RatFunc.X}

theorem map_eq_self_of_mem_coordinateSubfield {φ : M ≃+* M} (ht : φ (algebraMap (RatFunc k') M RatFunc.X) =
    algebraMap (RatFunc k') M RatFunc.X) : ∀ y ∈ CoordinateSubfield k' M, φ y = y := by
  have : CoordinateSubfield k' M ≤ RingHom.eqLocusField (φ : M →+* M) (RingHom.id _) := by
    apply Subfield.closure_le.2
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ht
  intro y hy
  exact this hy

omit [Algebra (RatFunc k') M] in
theorem ratFunc_mem_subfield_of_X_mem_of_C_mem (s : Subfield (RatFunc k')) (hX : RatFunc.X ∈ s)
    (hC : ∀ c : k', algebraMap k' (RatFunc k') c ∈ s) : ∀ r, r ∈ s := by
  have hP : ∀ P : Polynomial k', algebraMap (Polynomial k') (RatFunc k') P ∈ s := by
    intro P
    induction P using Polynomial.induction_on with
    | C c => rw [RatFunc.algebraMap_C]; exact hC c
    | add P Q hP hQ => rw [map_add]; exact s.add_mem hP hQ
    | monomial m c h =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact s.mul_mem h hX
  intro r
  rw [← RatFunc.num_div_denom r]
  exact s.div_mem (hP _) (hP _)

variable (hk : ∀ c : k', ∃ m : ℕ, 2 ≤ m ∧ c ^ m = c)
include hk

theorem isAlgebraic_coordinateSubfield_const (c : k') :
    IsAlgebraic (CoordinateSubfield k' M) (algebraMap (RatFunc k') M (algebraMap k' (RatFunc k') c)) := by
  obtain ⟨m, hm, hc⟩ := hk c
  refine ⟨X ^ m - X, FiniteField.X_pow_card_sub_X_ne_zero _ (by omega), ?_⟩
  simp only [map_sub, map_pow, aeval_X]
  rw [sub_eq_zero, ← map_pow, ← map_pow, hc]

theorem algebraMap_mem_algebraicClosure_coordinateSubfield (r : RatFunc k') :
    algebraMap (RatFunc k') M r ∈ algebraicClosure (CoordinateSubfield k' M) M := by
  let s := (algebraicClosure (CoordinateSubfield k' M) M).toSubfield.comap (algebraMap (RatFunc k') M)
  refine ratFunc_mem_subfield_of_X_mem_of_C_mem s ?_ ?_ r
  · show algebraMap (RatFunc k') M RatFunc.X ∈ algebraicClosure (CoordinateSubfield k' M) M
    rw [mem_algebraicClosure_iff]
    have : algebraMap (RatFunc k') M RatFunc.X = algebraMap (CoordinateSubfield k' M) M
      ⟨_, Subfield.subset_closure rfl⟩ := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  · intro c
    show _ ∈ algebraicClosure (CoordinateSubfield k' M) M
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_coordinateSubfield_const hk c

theorem isAlgebraic_coordinateSubfield [Algebra.IsAlgebraic (RatFunc k') M] (x : M) :
    IsAlgebraic (CoordinateSubfield k' M) x := by
  set A := algebraicClosure (CoordinateSubfield k' M) M
  have hx : IsAlgebraic (RatFunc k') x := Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨P, hP0, hP⟩ := hx
  let ρ : RatFunc k' →+* A :=
    (algebraMap (RatFunc k') M).codRestrict A.toSubfield (algebraMap_mem_algebraicClosure_coordinateSubfield hk)
  have hxA : IsAlgebraic A x := by
    refine ⟨P.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).2 hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP
  exact IsAlgebraic.restrictScalars (R := CoordinateSubfield k' M) (S := A) hxA

theorem finite_orbit_of_fixes_X [Algebra.IsAlgebraic (RatFunc k') M] (x : M) :
    {y | ∃ φ : M ≃+* M, φ (algebraMap (RatFunc k') M RatFunc.X) =
      algebraMap (RatFunc k') M RatFunc.X ∧ φ x = y}.Finite := by
  have hint : IsIntegral (CoordinateSubfield k' M) x := (isAlgebraic_coordinateSubfield hk x).isIntegral
  set P := minpoly (CoordinateSubfield k' M) x
  have hP0 : P ≠ 0 := minpoly.ne_zero hint
  refine (Polynomial.rootSet_finite P M).subset ?_
  rintro y ⟨φ, ht, rfl⟩
  let φA : M →ₐ[CoordinateSubfield k' M] M :=
    { (φ : M →+* M) with commutes' := fun r => map_eq_self_of_mem_coordinateSubfield ht r r.2 }
  rw [Polynomial.mem_rootSet_of_injective (algebraMap (CoordinateSubfield k' M) M).injective hP0]
  have := Polynomial.aeval_algHom_apply φA x P
  rw [minpoly.aeval, map_zero] at this
  exact this

end

end FamCut
end G
end PadicSections
