import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.FiniteCovers.Shadows.Notation

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places MeasureTheory Set Filter
variable {L L₁ L₂ : Lin} [World L] [Sheaves L] [Places L] [World L₁] [World L₂] [Sheaves L₂] [Places L₂] {Z : Flow} (S : Stage L Z)

structure IsWindow (ξ : ℝ) (U : Set Z) (V : L.Div) : Prop where
  nonneg : 0 ≤ V
  order_eq : ∀ᵐ v, order V v =
    ∑ᶠ p : Nat.Primes, U.indicator 1 (S.T.θ (p, v) * (Z.real ξ)⁻¹) * (Real.log p / p * S.Θ.primes.ord p v)

structure IsLimit {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) (e : Ext L₁ L₂) (ξ : ℕ → ℝ) (B : ℝ) (P : Probe L₂ Z) : Prop where
  law : P.μ.map P.ζ = volume.restrict (Z.pos ⁻¹' Ioo (-B) B)
  part {U} : MeasurableSet U → volume (frontier U) = 0 → U ⊆ Z.pos ⁻¹' Ioo (-B) B →
    ∃ V : L₁.Div, 0 ≤ V ∧ (∀ n, IsWindow S (ξ n) U (Λ.term n V)) ∧ order (e.div V) =ᵐ[volume] (P.ζ ⁻¹' U).indicator (order P.J)

variable (L₁ L₂) in
structure Remote where
  𝒰 : Ultrafilter ℕ
  Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁
  e : Ext L₁ L₂
  keeps : e.KeepsSlopes
  large : Integers.Large L₂
  Ω : SubField L₂
  closure : Closure Ω
  probe {ξ : ℕ → ℝ} (B : ℝ) : Tendsto ξ atTop atTop →
    ∃ (φ : ℕ → ℕ) (P : Probe L₂ Z), StrictMono φ ∧ P.Over Ω ∧ IsLimit S Λ e (ξ ∘ φ) B P

end FiniteCoverTheory.Shadows
