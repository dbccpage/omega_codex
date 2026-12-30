import Gln.ForMathlib.LinearAlgebra.Denominator.Basic
import Gln.ForMathlib.LinearAlgebra.Integral.IntegerMatrix

open Matrix

variable {ι : Type*}

namespace Submodule

variable [Fintype ι]

theorem exists_projection_of_isDedekindDomain (R : Type*) {K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (U : Submodule K (ι → K)) : ∃ p : Matrix ι ι R,
      (∀ x, p.map (algebraMap R K) *ᵥ x ∈ U) ∧ ∀ x ∈ U, p.map (algebraMap R K) *ᵥ x = x := by
  classical
  let g : (ι → R) →ₗ[R] (ι → K) ⧸ U := U.mkQ.restrictScalars R ∘ₗ (Algebra.linearMap R K).compLeft ι
  let f := g.rangeRestrict
  have : Module.IsTorsionFree R ((ι → K) ⧸ U) := .trans_faithfulSMul R K _
  have := Module.finitePresentation_of_finite R g.range
  have : Module.Projective R g.range := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective g.range_rangeRestrict
  let p := LinearMap.toMatrix' (.id - s ∘ₗ f)
  have value (a : ι → R) :
      p.map (algebraMap R K) *ᵥ (algebraMap R K ∘ a) =
        algebraMap R K ∘ a - algebraMap R K ∘ s (f a) :=
    funext fun i ↦ by rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]; simp
  have multiple (x : ι → K) : ∃ (c : Kˣ) (a : ι → R), c • (algebraMap R K ∘ a) = x := by
    obtain ⟨b, integral⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
    choose a ha using integral
    exact ⟨(IsLocalization.map_units K b).unit⁻¹, a,
      funext (by simp [ha, Units.smul_def, Algebra.smul_def])⟩
  refine ⟨p, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, a, rfl⟩ := multiple x
    rw [mulVec_smul, value]
    have same : g a = g (s (f a)) := congr(($hs (f a)).1).symm
    exact U.smul_mem _ ((Submodule.Quotient.eq U).1 same)
  · obtain ⟨c, a, rfl⟩ := multiple x
    have zero : f a = 0 := Subtype.ext ((Quotient.mk_eq_zero U).2 ((U.smul_mem_iff' c).1 hx))
    simp [mulVec_smul, value, zero]

theorem exists_integral_projection (U : Submodule ℚ (ι → ℚ)) : ∃ p : Matrix ι ι ℤ,
    (∀ x, p.map (↑) *ᵥ x ∈ U) ∧ ∀ x ∈ U, p.map (↑) *ᵥ x = x :=
  U.exists_projection_of_isDedekindDomain ℤ

end Submodule
