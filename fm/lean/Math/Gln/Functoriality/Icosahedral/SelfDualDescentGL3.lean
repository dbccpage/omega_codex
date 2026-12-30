import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
open NumberField Filter
open scoped Classical
noncomputable section
namespace IcosahedralArtin.A
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
def symmetricSquareEulerFactor (a x : ℂ) : ℂ := (1 - a ^ 2 * x) * (1 - a * x) * (1 - x) ^ 2 * (1 - a⁻¹ * x) * (1 - a⁻¹ ^ 2 * x)
def SelfDualDescentGL3 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (A : Cusp k (Fin 3)) (a : AutomorphicTensorProduct.Pl k → ℂ) (f : ℂ → ℂ), A.Unitary → A.dual = A →
  (∀ v, (A.loc v).Sph ∧ sat (A.loc v) = {a v, 1, (a v)⁻¹} ∧ ‖a v‖ = 1) → (∃ v, a v = 1) →
  Differentiable ℂ f → RankinSelbergTheory.Poly f → f 1 ≠ 0 →
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : AutomorphicTensorProduct.Pl k => (symmetricSquareEulerFactor (a v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s / (s - 1))) →
  ∃ π₁ π₂ : Cusp k (Fin 2), π₁.Unitary ∧ π₂.Unitary ∧
    ∀ᶠ v in cofinite, tens (sat (π₁.loc v)) (sat (π₂.loc v)) = {a v, 1, 1, (a v)⁻¹}
end IcosahedralArtin.A
