import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def IsNotEigenvector (φ : MulAut F) (V : Subgroup F) (z : F) : Prop :=
  ¬ ∃ (j : ℕ) (u : ℤ_[p]), Keeps (φ ^ p ^ j : MulAut F) V ∧
    ∀ lam, IsHom p V lam → lam ((φ ^ p ^ j : MulAut F) z) = u * lam z

def HasGrowthOrderAt (Q : Dist p F) (i : ℕ) (V : Subgroup F) (z : F) : Prop :=
  ∃ (n₀ : ℕ) (C : ℝ), ∀ k ≥ n₀, ∀ z' : F, z⁻¹ * z' ∈ NN p n₀ V → ∀ f,
    IsInd p f {x | z'⁻¹ * x ∈ NN p k V} → ‖(V.index : ℂ_[p]) * Q f‖ ≤ C * (p : ℝ) ^ (i * k)

def PP (φ : MulAut F) (Q : Dist p F) (i : ℕ) : Prop :=
  ∀ (V : Subgroup F) (z : F), IsOpen (V : Set F) → z ∈ V → z ∉ NN p 1 V → IsNotEigenvector p φ V z →
    HasGrowthOrderAt p Q i V z

def VanAt (Q : Dist p F) (V : Subgroup F) (z : F) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z' : F, z⁻¹ * z' ∈ NN p n₀ V → ∀ f : LocallyConstant F ℂ_[p],
    IsInd p f {x | z'⁻¹ * x ∈ NN p n V} → Q f = 0

def TopHyp (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ) : Prop :=
  Continuous φ ∧ ProP p F ∧ χ ∈ U2 p ∧
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasLinearRankGrowth p V ∧ HasCosetGrowthOrder p Q j V ∧
      HasIntegralCharacterTransform p Q V ∧ IsCharacterEquivariant p φ χ Q V ∧ PowerTrivialModLevel p φ V) ∧ (∀ g : F, Inv p Q fun x => g * x * g⁻¹)

end Group

def NEOpen_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F)
    (V : Subgroup F), Continuous φ → IsOpen (V : Set F) → HasAbelianisationCoordinates p V → PowerTrivialModLevel p φ V →
    ∀ d ∈ V, IsNotEigenvector p φ V d → ∃ O : Set F, IsOpen O ∧ d ∈ O ∧ O ⊆ V ∧ ∀ y ∈ O, IsNotEigenvector p φ V y

def GroupGrowthOrderDescent : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ),
    TopHyp p φ χ Q j →
    (∀ i : ℕ, PP p φ Q (i + 2) → PP p φ Q (i + 1)) ∧
    (PP p φ Q 1 → ∀ (V : Subgroup F) (z : F), IsOpen (V : Set F) → z ∈ V → z ∉ NN p 1 V →
      IsNotEigenvector p φ V z → VanAt p Q V z)

def FinalStep : Prop := NEOpen_Cut p → GroupGrowthOrderDescent p → ProcyclicMomentsTheorem p

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
