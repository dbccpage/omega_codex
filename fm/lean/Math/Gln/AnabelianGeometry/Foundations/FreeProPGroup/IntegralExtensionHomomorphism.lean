import Mathlib

namespace PadicSections
namespace U
namespace SpecExtA

theorem SpecExtA_extend {D B K : Type} [CommRing D] [CommRing B] [Algebra D B]
    [Algebra.IsIntegral D B] [Field K] [IsAlgClosed K] (φ : D →+* K)
    (hker : RingHom.ker (algebraMap D B) ≤ RingHom.ker φ) :
    ∃ ψ : B →+* K, ψ.comp (algebraMap D B) = φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal B) (by
      intro x hx
      apply hker
      simpa [Ideal.mem_comap, RingHom.mem_ker] using hx)
  let D' := D ⧸ Q.comap (algebraMap D B)
  let B' := B ⧸ Q
  let χ : D' →+* K := (RingHom.kerLift φ).comp (Ideal.quotEquivOfEq hQP).toRingHom
  have hχ : Function.Injective χ :=
    (RingHom.kerLift_injective φ).comp (Ideal.quotEquivOfEq hQP).injective
  let : IsDomain D' := hχ.isDomain _
  let : Algebra D' K := χ.toAlgebra
  have : Module.IsTorsionFree D' K := (Module.isTorsionFree_iff_algebraMap_injective).2 hχ
  have : Module.IsTorsionFree D' B' :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral D' B' := Algebra.IsIntegral.quotient
  have : Algebra.IsAlgebraic D' B' := Algebra.IsIntegral.isAlgebraic
  let ψ0 : B' →ₐ[D'] K := IsAlgClosed.lift
  refine ⟨ψ0.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext d
  have h1 : (Ideal.Quotient.mk Q) (algebraMap D B d) =
      algebraMap D' B' (Ideal.Quotient.mk _ d) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1, ψ0.commutes]
  rfl

end SpecExtA
end U
end PadicSections
