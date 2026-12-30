import Mathlib

namespace PadicSections
namespace G
namespace EmbeddingsDifferByAutomorphism

open Polynomial

theorem exists_tau {K E B : Type} [Field K] [Field E] [Algebra K E] [Field B] [IsAlgClosed E]
    [Algebra.IsAlgebraic K E] (J J' : E →+* B)
    (h : ∀ x : K, J' (algebraMap K E x) = J (algebraMap K E x)) :
    ∃ τ : E ≃ₐ[K] E, ∀ x, J' x = J (τ x) := by
  have hr : ∀ x : E, ∃ y, J y = J' x := by
    intro x
    have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hs : ((minpoly K x).map (algebraMap K E)).Splits := IsAlgClosed.splits _
    have hc : J'.comp (algebraMap K E) = J.comp (algebraMap K E) := RingHom.ext h
    have hf0 : (minpoly K x).map (J'.comp (algebraMap K E)) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hx)
    have hroot : J' x ∈ ((minpoly K x).map (J'.comp (algebraMap K E))).roots := by
      rw [Polynomial.mem_roots hf0, Polynomial.IsRoot, Polynomial.eval_map,
        ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    rw [hc, ← Polynomial.map_map, hs.roots_map J] at hroot
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hroot
    exact ⟨y, hy⟩
  choose σf hσ using hr
  have hJ : Function.Injective J := J.injective
  let σ : E →ₐ[K] E :=
    { toFun := σf
      map_one' := hJ (by rw [hσ, map_one, map_one])
      map_mul' := fun a b => hJ (by rw [map_mul, hσ, hσ, hσ, map_mul])
      map_zero' := hJ (by rw [hσ, map_zero, map_zero])
      map_add' := fun a b => hJ (by rw [map_add, hσ, hσ, hσ, map_add])
      commutes' := fun c => hJ (by rw [hσ, h]) }
  have hb : Function.Bijective σ := Algebra.IsAlgebraic.algHom_bijective σ
  refine ⟨AlgEquiv.ofBijective σ hb, fun x => ?_⟩
  rw [AlgEquiv.ofBijective_apply]
  exact (hσ x).symm

end EmbeddingsDifferByAutomorphism
end G
end PadicSections
