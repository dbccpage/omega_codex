import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def OrderOneCellMassBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (j : ℕ), FT p μ 1 →
    (∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ a f, IsInd p f (cell p n a) → ‖μ f‖ ≤ C * (p : ℝ) ^ (j * n)) →
    ∀ a f, IsInd p f (cell p 1 a) → ‖μ f‖ ≤ (p : ℝ) ^ (2 * j)

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def PowerNearlyFixesHoms (φ : MulAut F) (V : Subgroup F) : Prop :=
  ∃ c : ℕ, Keeps (φ ^ p ^ c : MulAut F) V ∧ ∀ lam, IsHom p V lam → ∀ x ∈ V,
    ‖lam ((φ ^ p ^ c : MulAut F) x) - lam x‖ ≤ (p : ℝ) ^ (-2 : ℤ)
end Group

def MomentVanishingWithoutRank : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ),
    Continuous φ → ProP p F → χ ∈ U2 p →
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasCosetGrowthOrder p Q j V ∧
      HasIntegralCharacterTransform p Q V ∧ IsCharacterEquivariant p φ χ Q V ∧ PowerNearlyFixesHoms p φ V) → (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ EigenclassElements p φ, f d = 0) → Q f = 0

def PresentationAbelianisationHeisenberg : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F],
    (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∨ IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V

end
end AbsoluteGrothendieck.ScaledProcyclicMoments
