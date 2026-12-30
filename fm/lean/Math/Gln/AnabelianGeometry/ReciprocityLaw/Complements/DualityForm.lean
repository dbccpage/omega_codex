import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Duality
open Matrix Reduction

variable {k : Type} [Field k] (D : FieldCurve k) (ℓ : ℕ) [Fact ℓ.Prime]

structure SymplecticBasis where
  g : ℕ
  x : Fin g ⊕ Fin g → D.geometric
  π : Fin g ⊕ Fin g → cohomology D ℓ
  dual : of (fun i j => (π i).1 (x j)) = 1
  span : ∀ (f : cohomology D ℓ) y, f.1 y = ∑ i, f.1 (x i) * (π i).1 y
  similitude : ∀ s : D.Ω ≃ₐ[D.F] D.Ω,
    of (fun i j => (π i).1 (MulAut.conjNormal s (x j))) * J (Fin g) ℚ_[ℓ] *
      (of fun i j => (π i).1 (MulAut.conjNormal s (x j)))ᵀ =
    ((cyclotomicCharacter D.Ω ℓ s.toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ]) • J (Fin g) ℚ_[ℓ]

variable {D ℓ}

theorem SymplecticBasis.exists_form (S : SymplecticBasis D ℓ) {N : ℕ}
    (b : Module.Basis (Fin N) ℚ_[ℓ] (cohomology D ℓ)) :
    ∃ W W' : Matrix (Fin N) (Fin N) ℚ_[ℓ], W * W' = 1 ∧ ∀ s M, ActsBy b s M →
      M * W * Mᵀ = ((cyclotomicCharacter D.Ω ℓ s.toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ]) • W := by
  let A : Matrix (Fin N) (Fin S.g ⊕ Fin S.g) ℚ_[ℓ] := of fun i j => (b i).1 (S.x j)
  let B : Matrix (Fin S.g ⊕ Fin S.g) (Fin N) ℚ_[ℓ] := of fun i => b.repr (S.π i)
  have hBA : B * A = 1 := S.dual ▸ Matrix.ext fun i j => by
    refine .trans ?_ (congrArg (·.1 (S.x j)) (b.sum_repr (S.π i)))
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  have hAB : A * B = 1 := Matrix.ext fun i j => by
    have : b i = ∑ m, A i m • S.π m := Subtype.ext <| funext fun y => by
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact S.span _ y
    simpa [mul_apply, B, one_apply, Finsupp.single_apply] using (congrArg (b.repr · j) this).symm
  refine ⟨A * J (Fin S.g) ℚ_[ℓ] * Aᵀ, -(Bᵀ * J (Fin S.g) ℚ_[ℓ] * B), ?_, fun s M hM => ?_⟩
  · calc _ = -(A * (J (Fin S.g) ℚ_[ℓ] * (B * A)ᵀ * J (Fin S.g) ℚ_[ℓ]) * B) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by simp [hBA, J_squared, hAB]
  have h : M * A = A * of fun i j => (S.π i).1 (MulAut.conjNormal s (S.x j)) :=
    Matrix.ext fun i j =>
      (congrFun (hM (S.x j) (MulAut.conjNormal s (S.x j)) rfl) i).symm.trans (S.span _ _)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Aᵀ, ← transpose_mul, h]
  simpa [Matrix.mul_assoc] using congrArg (A * · * Aᵀ) (S.similitude s)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Duality
