import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial
open scoped nonZeroDivisors

theorem exists_ringHom_eq_ratFunc_eval {F L : Type} [Field F] [Field L] (f : F →+* L) (a : L)
    (hT : ∀ Q : F[X], Q ≠ 0 → Q.eval₂ f a ≠ 0) :
    ∃ Φ : RatFunc F →+* L, (∀ h, Φ h = RatFunc.eval f a h) ∧
      ∀ P : F[X], Φ (algebraMap F[X] (RatFunc F) P) = P.eval₂ f a := by
  have hφ : F[X]⁰ ≤ L⁰.comap (Polynomial.eval₂RingHom f a) := fun Q hQ =>
    mem_nonZeroDivisors_of_ne_zero (hT Q (nonZeroDivisors.ne_zero hQ))
  refine ⟨RatFunc.liftRingHom _ hφ, fun h => ?_, fun P => ?_⟩
  · rw [RatFunc.liftRingHom_apply]; rfl
  · rw [RatFunc.liftRingHom_algebraMap]; rfl

theorem exists_ratFunc_ringHom_extending_map {F : Type} [Field F] (τ : F →+* F) :
    ∃ Ψ : RatFunc F →+* RatFunc F, ∀ P : F[X],
      Ψ (algebraMap F[X] (RatFunc F) P) = algebraMap F[X] (RatFunc F) (P.map τ) := by
  have hφ : F[X]⁰ ≤ (RatFunc F)⁰.comap
      ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom τ)) := fun Q hQ =>
    mem_nonZeroDivisors_of_ne_zero (RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff τ.injective).mpr (nonZeroDivisors.ne_zero hQ)))
  exact ⟨RatFunc.liftRingHom _ hφ, fun P => by rw [RatFunc.liftRingHom_algebraMap]; rfl⟩

theorem ratFunc_ringHom_ext_polynomial {F L : Type} [Field F] [Field L] (j j' : RatFunc F →+* L)
    (h : ∀ P : F[X], j (algebraMap F[X] (RatFunc F) P) = j' (algebraMap F[X] (RatFunc F) P)) :
    j = j' :=
  IsLocalization.ringHom_ext (nonZeroDivisors F[X]) (RingHom.ext h)

theorem eval_ne_zero_of_notMem_integrally_closed {A : Type} [Field A] (k : Subfield A) (hc : ∀ x : A, IsIntegral k x → x ∈ k)
    {F : Type} [Field F] (c : F →+* k) (a : A) (ha : a ∉ k) (Q : F[X]) (hQ : Q ≠ 0) :
    Q.eval₂ (k.subtype.comp c) a ≠ 0 := by
  intro h
  rw [← Polynomial.eval₂_map] at h
  apply ha
  apply hc
  refine IsAlgebraic.isIntegral ⟨Q.map c, (Polynomial.map_ne_zero_iff c.injective).mpr hQ, ?_⟩
  rw [Polynomial.aeval_def]
  exact h

end G
end PadicSections
