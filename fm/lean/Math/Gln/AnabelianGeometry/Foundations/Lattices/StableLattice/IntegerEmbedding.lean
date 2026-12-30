import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.IntegerRing
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.NormOfPrime

set_option linter.unusedSectionVars false

noncomputable section

namespace PadicSections
namespace G
namespace PadicIntegerEmbedding

open FunctionFieldLFunctionRoots

attribute [local instance] CoefficientRingDVR.padicIntAlgebra₃

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

def integersEmbedding₂ (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) : integralClosure ℤ_[l] E →+* EllAdicAlgClosure l :=
  (j : E →+* EllAdicAlgClosure l).comp (integralClosure ℤ_[l] E).val.toRingHom

theorem integersEmbedding_apply (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (o : integralClosure ℤ_[l] E) : integersEmbedding₂ j o = j (o : E) := rfl

theorem nrm (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (x : E) : ‖j x‖ = spectralNorm ℚ_[l] E x := by
  rw [← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [minpoly.algHom_eq j j.injective]

theorem jO_injective (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) : Function.Injective (integersEmbedding₂ j) :=
  (RingHom.injective (j : E →+* EllAdicAlgClosure l)).comp Subtype.val_injective

theorem norm_jO_le_one (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (o : integralClosure ℤ_[l] E) : ‖integersEmbedding₂ j o‖ ≤ 1 := by
  rw [integersEmbedding_apply, nrm]
  exact CoefficientRingDVR.norm_le_of_int o.2

theorem mem_of (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (x : E) (h : ‖j x‖ ≤ 1) : x ∈ integralClosure ℤ_[l] E := by
  rw [nrm] at h
  exact CoefficientRingDVR.int_of_norm_le h

theorem l_ne (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) : ((l : ℕ) : E) ≠ 0 := by
  intro h
  have h1 := norm_prime_Om_pos l
  have h2 : j ((l : ℕ) : E) = ((l : ℕ) : EllAdicAlgClosure l) := map_natCast j l
  rw [h, map_zero] at h2
  rw [← h2, norm_zero] at h1
  exact lt_irrefl _ h1

theorem ideal_iff (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (o : integralClosure ℤ_[l] E) (c : ℕ) :
    o ∈ Ideal.span {((l : ℕ) : integralClosure ℤ_[l] E) ^ c} ↔ ‖integersEmbedding₂ j o‖ ≤ ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ c := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    have := norm_jO_le_one j a
    have h0 := norm_prime_Om_pos l
    calc ‖integersEmbedding₂ j a‖ * ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ c ≤ 1 * ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ c :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  · intro h
    have hl := l_ne j
    have h0 := norm_prime_Om_pos l
    set x : E := (o : E) / ((l : ℕ) : E) ^ c with hx
    have hjx : ‖j x‖ ≤ 1 := by
      rw [hx, map_div₀, map_pow, map_natCast, norm_div, norm_pow]
      rw [div_le_one (by positivity)]
      exact h
    refine ⟨⟨x, mem_of j x hjx⟩, Subtype.ext ?_⟩
    show x * ((l : ℕ) : E) ^ c = (o : E)
    rw [hx, div_mul_cancel₀ _ (pow_ne_zero _ hl)]

end PadicIntegerEmbedding
end G
end PadicSections
