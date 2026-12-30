import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def OpenSubgroupHasThreeCusps : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F), MarkSys p α β x → 3 ≤ n →
    ∀ (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V), IsOpen (V : Set F) →
      MarkSys p α' β' y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y → 3 ≤ n'

def LinearFormsSeparateSumZeroFamily : Prop := ∀ (h N : ℕ) (x : Fin N → Fin h → ℤ_[p]), ∑ i, x i = 0 →
    (∀ s : Fin N → ℤ_[p], ∑ i, s i • x i = 0 → ∀ i j, s i = s j) →
    ∃ m : ℕ, ∀ t : Fin N → ℤ_[p], ∑ i, t i = 0 → ∃ l : Fin h → ℤ_[p], ∀ i, l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t i

def CommonHomOnPPowerRootsOfUnity : Prop := ∀ (N : ℕ) (φ : Fin N → ℂ_[p] → ℂ_[p]), 3 ≤ N → isCompatibleRootsOfUnity p (eps p) → (∀ i, φ i 1 = 0) →
    (∀ ζ ζ' : ℂ_[p], DeterminantFactorization.Tor p ![ζ, ζ'] → ∀ e e' : Fin N,
      (e ≠ e' → ∃ k : ℤ, φ e ζ + φ e' ζ⁻¹ = k) ∧
      (∀ e'' : Fin N, e ≠ e' → e ≠ e'' → e' ≠ e'' → ∃ k : ℤ, φ e ζ + φ e' ζ' + φ e'' (ζ * ζ')⁻¹ = k) ∧
      ∃ k : ℤ, φ e ζ - φ e' ζ = k) →
    (∀ (e : Fin N) (ν : ℕ) (ζ : ℂ_[p]), 0 < ν → IsPrimitiveRoot ζ (p ^ ν) → ‖φ e ζ‖ = (p : ℝ) ^ ν) →
    ∃ hh : ℤ_[p], hh ≠ 0 ∧ ∀ (i : Fin N) (ν : ℕ) (a : ℤ_[p]),
      ‖(p : ℂ_[p]) ^ ν * φ i (eps p ν ^ (PadicInt.toZModPow ν a).val) + GaussFieldAbelConverse.zc p (hh * a)‖ ≤ ((p : ℝ) ^ ν)⁻¹

def CuspClassesOnlySumRelation : Prop := InC p → GaussFieldCocycleHypotheses p → ∀ X : Ctx p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X), M.IsFull →
    ∀ (g' n' : ℕ) (α' β' : Fin g' → M.V) (y : Fin n' → M.V), MarkSys p α' β' y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    ∀ s : Fin n' → ℤ_[p], ∑ e, s e • M.ab (y e : X.F) = 0 → ∀ e e', s e = s e'

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
