import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.DimensionCount

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

structure sh_H (W N : Subgroup F) (g h : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ab : F → Fin h → ℤ_[p])
    (ψ : W →* (padicIntMvPowerSeries p h)ˣ) : Prop where
  p2 : p ≠ 2
  h2 : 2 ≤ h
  P : ProP p F
  Wo : IsOpen (W : Set F)
  S : Sys p W g s
  C : Chr p W ab ψ
  NLeW : N ≤ W
  Nn : ∀ v ∈ W, ∀ y ∈ N, v * y * v⁻¹ ∈ N
  abN : ∀ y ∈ N, ab y = 0
  Ok : (al p s ab ψ N).Ok
  ch : ∀ y : W, ∃ k, IsChainOf₂ p s ψ y k

structure sh_L (W : Subgroup F) {h : ℕ} (ab : F → Fin h → ℤ_[p]) (M : Subgroup F) (k : ℕ)
    (Ξ : Set (Fin h → ℂ_[p])) : Prop where
  MLeW : M ≤ W
  ker : ∀ v ∈ W, (∀ j, (p : ℤ_[p]) ^ k ∣ ab v j) → v ∈ M
  XiEq₂ : Ξ = {ζ | ζ ∈ Lev p h k ∧ ∀ v ∈ M, ev p ζ (th p (ab v)) = 1}

open Classical in
def sh_chi (W : Subgroup F) {h : ℕ} (ψ : W →* (padicIntMvPowerSeries p h)ˣ) (ζ : Fin h → ℂ_[p]) : W →* ℂ_[p]ˣ :=
  if hE : ∃ E : padicIntMvPowerSeries p h →+* ℂ_[p], ∀ f, E f = ev p ζ f then
    (Units.map (Classical.choose hE : padicIntMvPowerSeries p h →+* ℂ_[p]).toMonoidHom).comp ψ
  else 1

def sh_X (A : ChainFormData p) (ζ : Fin A.h → ℂ_[p]) : Submodule ℂ_[p] (Fin A.R → ℂ_[p]) :=
  sh_ann (ℂ_[p] ∙ A.ρz ζ)
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
