import Mathlib
import Gln.AlgebraicGeometry.Resolution.Descent.LiftStandardSmooth

universe u

open scoped TensorProduct

namespace Hironaka

namespace LiftStandardSmooth

section Dimension

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite ι] [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

theorem liftSubmersive_dimension :
    (liftSubmersive hsurj P).dimension = P.dimension := by
  have hu : Nat.card Unit = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_unit]
  have h1 : Nat.card (Unit ⊕ ι) = Nat.card ι + 1 := by
    rw [Nat.card_sum, hu]
    omega
  have h2 : Nat.card (Unit ⊕ σ) = Nat.card σ + 1 := by
    rw [Nat.card_sum, hu]
    omega
  show Nat.card (Unit ⊕ ι) - Nat.card (Unit ⊕ σ) = Nat.card ι - Nat.card σ
  rw [h1, h2]
  omega

theorem exists_submersivePresentation_liftAlgebra_dimension
    [Algebra S B] [IsScalarTower S R B] :
    ∃ Q : Algebra.SubmersivePresentation S (LiftAlgebra hsurj P) (Unit ⊕ ι) (Unit ⊕ σ),
      Q.dimension = P.dimension :=
  ⟨liftSubmersive hsurj P, liftSubmersive_dimension hsurj P⟩

end Dimension

end LiftStandardSmooth

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem exists_lift_of_isStandardSmoothOfRelativeDimension (r : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension r R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmoothOfRelativeDimension r S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  have hinst : Algebra.IsStandardSmoothOfRelativeDimension r R B := ‹_›
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ := hinst.out
  have : Finite ι := hι
  have : Finite σ := hσ
  refine ⟨LiftStandardSmooth.LiftAlgebra hsurj P, inferInstance, inferInstance,
    LiftStandardSmooth.liftChart hsurj P, ?_,
    LiftStandardSmooth.liftChart_surjective hsurj P,
    LiftStandardSmooth.baseChangeEquiv hsurj P,
    LiftStandardSmooth.baseChangeEquiv_one_tmul hsurj P⟩
  exact ⟨⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance,
    LiftStandardSmooth.liftSubmersive hsurj P,
    (LiftStandardSmooth.liftSubmersive_dimension hsurj P).trans hdim⟩⟩

end Statement

end Hironaka
