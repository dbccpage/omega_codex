import Gln.Functoriality.SmallRank.Statements.MaassForms.GL2Hypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory
open scoped MatrixGroups ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
def IsRat (F : Type) [Field F] [NumberField F] : Prop := Function.Surjective (algebraMap ℚ F)
def nn {A : Type} [CommRing A] (x : A) : GL (Fin 2) A :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def StCuspQ : Prop := ∀ (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ), IsMaass Γ lam f →
  ∀ (α : GL (Fin 2) ℚ) (M : ℕ), 0 < M → ∀ γ ∈ Γ,
    (α * nn (M : ℚ) * α⁻¹).val = γ.val.map (Int.cast : ℤ → ℚ) →
    ∀ z : ℍ, ∫ x in (0 : ℝ)..M, f (GeneralLinearGroup.map (Rat.castHom ℝ) α • (x +ᵥ z)) = 0
def StLapInv : Prop := ∀ (f : ℍ → ℂ) (g : GL (Fin 2) ℝ), 0 < g.val.det →
  ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im} →
  ContDiffOn ℝ ∞ ((fun z => f (g • z)) ∘ ofComplex) {z | 0 < z.im} ∧
    ∀ z, hyperbolicLaplacian (fun z => f (g • z)) z = hyperbolicLaplacian f (g • z)
def StArith : Prop := IsRat RatAsTotallyRealField.K ∧ ∀ (F : Type) [Field F] [NumberField F], IsRat F →
  (∀ x : F, (∀ v : Pl F, ‖toV v x‖ ≤ 1) → ∃ n : ℤ, x = n) ∧
  (∀ (n : ℤ) (N : ℕ), N ≠ 0 → (∀ v : Pl F, ‖(n : Fv F v)‖ ≤ ‖(N : Fv F v)‖) → (N : ℤ) ∣ n) ∧
  ∀ p : ℕ, p.Prime → ∃ v v₀ : Pl F, v ≠ v₀ ∧ ‖(p : Fv F v)‖ = (p : ℝ)⁻¹ ∧
    (∀ w : Pl F, w ≠ v → ‖(p : Fv F w)‖ = 1) ∧ ∀ N : ℕ, ¬ p ∣ N → ‖(N : Fv F v)‖ = 1
def StCoset : Prop := ∀ (F : Type) [Field F] [NumberField F], IsRat F → ∀ (p : ℕ) (hp : p.Prime)
  (v : Pl F), ‖(p : Fv F v)‖ = (p : ℝ)⁻¹ →
  (∀ m : GL (Fin 2) (Fv F v), IsIntegralMatrix₃ v m.val → ‖m.val.det‖ = (p : ℝ)⁻¹ →
    ∃ i, (al _ p hp i)⁻¹ * m ∈ IntegralGLSubgroup v (Fin 2)) ∧
  ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i,
    (al _ p hp (σ i))⁻¹ * (k * al _ p hp i) ∈ IntegralGLSubgroup v (Fin 2)
def StBound : Prop := ∀ (F : Type) [Field F] [NumberField F], IsRat F → ∀ (p : ℕ) (hp : p.Prime)
  (v : Pl F), ‖(p : Fv F v)‖ = (p : ℝ)⁻¹ → ∀ (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)) (𝔣 : Fam 2 v)
  (z : Fin 𝔣.β.r → ℂ) (y : ρ.Y) (c : ℂ), Function.Injective 𝔣.β.blk → (∀ i g, (𝔣.δ i).π g = 1) →
  (∀ i, (z i).re = 0) → AutomorphicComparison.Quo (𝔣.InducedFamilySpace z) ρ → y ≠ 0 → (∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) →
  ∑ i, ρ.π (al _ p hp i) y = c • y → ‖c‖ ≤ 2 * Real.sqrt p
end MaassForm
