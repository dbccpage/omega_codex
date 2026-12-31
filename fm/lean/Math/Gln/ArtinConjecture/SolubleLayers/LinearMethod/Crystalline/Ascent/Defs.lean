import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
open scoped Matrix
namespace ArtinSoluble.L.Crys.Geo.Step
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {S' : Site p C A ν} {X : Geo S} {X' : Geo S'} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} (E : X.Step X')

def IsConjugateSumMultiple (χ : S.X) (c' : S'.V A) (c : S.V A) : Prop :=
  ∃ t, ∀ (g : S.H S.v) (g' : Fin p → S'.H S'.v), (∀ k, (g' k).1 = ((E.σ ^ k.1)⁻¹ * g * E.σ ^ k.1).1) →
    ∑ k, X.tw X.ι χ (X.dec S.v (E.σ ^ k.1)) *ᵥ (fun j => c' (S'.v, j) (g' k)) =
      p • (fun j => c (S.v, j) g) + (X.tw X.ι χ (X.dec S.v g) *ᵥ t - t)

def Ascends (M : S.Comp ρ) (M' : S'.Comp ρ) : Prop :=
  ∀ χ, E.Fine χ → ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → LinearIndependent C (S.vec₀ x) → ∃ y x', y 0 = x ∧ E.IsSplit χ y x' ∧
    ∀ m ∈ Submodule.span C (.range (S.vec₀ x)), ∃ w ∈ Submodule.span A (.range (S.vec x)), ∃ w' ∈ Submodule.span A (.range (S'.vec x')),
      (∀ b, red C (w b) = m b) ∧ E.Res X.ι₀ χ 0 m (fun b => red C (w' b)) ∧ E.IsConjugateSumMultiple χ (M'.m (χ.comp E.φ) w') (M.m χ w)

end ArtinSoluble.L.Crys.Geo.Step
