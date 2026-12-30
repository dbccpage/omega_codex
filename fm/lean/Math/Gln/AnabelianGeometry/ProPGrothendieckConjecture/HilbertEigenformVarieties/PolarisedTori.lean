import Mathlib
noncomputable section
namespace HilbertEigenformVarieties
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
abbrev Qb : Type := algebraicClosure ℚ ℂ
end
section
open scoped Classical ComplexConjugate
open Complex MeasureTheory
abbrev TorusAmbientSpace (g : ℕ) := EuclideanSpace ℂ (Fin g)
structure Pol {g : ℕ} (Λ : AddSubgroup (TorusAmbientSpace g)) : Prop where
  lat : ∃ B : Module.Basis (Fin (2 * g)) ℝ (TorusAmbientSpace g), (Submodule.span ℤ (Set.range B)).toAddSubgroup = Λ
  int : ∀ v ∈ Λ, ∀ w ∈ Λ, ∃ k : ℤ, (inner ℂ v w).im = k
end
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
def Fix (S : Finset Qb) (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ S, σ x = x
end
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
variable {F : IntermediateField ℚ Qb} [NumberField F] (W : WeierstrassCurve F)
abbrev ComplexAutomorphismsOver (F : IntermediateField ℚ Qb) := ℂ ≃ₐ[F] ℂ
def ThetaFunctions {g : ℕ} (Λ : AddSubgroup (TorusAmbientSpace g)) (k : ℕ) : Set (TorusAmbientSpace g → ℂ) :=
  {f | Differentiable ℂ f ∧ ∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (2 * k * Real.pi * (inner ℂ l z + inner ℂ l l / 2)) * f z}
structure ThetaSemilinearAction {g : ℕ} (Λ : AddSubgroup (TorusAmbientSpace g)) (α : ComplexAutomorphismsOver F →* AddMonoid.End (TorusAmbientSpace g ⧸ Λ)) : Prop where
  pol : Pol Λ
  th : ∀ k, ∃ (Φ : ComplexAutomorphismsOver F → (TorusAmbientSpace g → ℂ) → TorusAmbientSpace g → ℂ) (S : Finset Qb) (B : Set (TorusAmbientSpace g → ℂ)), (Submodule.span ℂ B : Set _) = ThetaFunctions Λ k ∧ (∀ σ, Fix S σ.toRingEquiv → ∀ f ∈ B, Φ σ f = f) ∧
    ∀ σ, (∀ f ∈ ThetaFunctions Λ k, Φ σ f ∈ ThetaFunctions Λ k) ∧ ∀ x y : TorusAmbientSpace g, α σ x = y → ∃ c ≠ 0, ∀ f ∈ ThetaFunctions Λ k, Φ σ f y = c * σ (f x)
end
section
open scoped Classical NumberField
open NumberField IsDedekindDomain
structure AV (F : IntermediateField ℚ Qb) (g : ℕ) where
  Λ : AddSubgroup (TorusAmbientSpace g)
  α : ComplexAutomorphismsOver F →* AddMonoid.End (TorusAmbientSpace g ⧸ Λ)
  ok : ThetaSemilinearAction Λ α
namespace AV
variable {F : IntermediateField ℚ Qb} {g g' : ℕ} (A : AV F g)
abbrev Pt : Type := TorusAmbientSpace g ⧸ A.Λ
def Hom (A' : AV F g') (t : A.Pt →+ A'.Pt) : Prop := (∃ f : TorusAmbientSpace g →ₗ[ℂ] TorusAmbientSpace g', ∀ z : TorusAmbientSpace g, t z = f z) ∧ ∀ σ x, t (A.α σ x) = A'.α σ (t x)
end AV
def IntegersInComplex (K : IntermediateField ℚ ℂ) : Subring ℂ := K.toSubring ⊓ (integralClosure ℤ ℂ).toSubring
end
end HilbertEigenformVarieties
