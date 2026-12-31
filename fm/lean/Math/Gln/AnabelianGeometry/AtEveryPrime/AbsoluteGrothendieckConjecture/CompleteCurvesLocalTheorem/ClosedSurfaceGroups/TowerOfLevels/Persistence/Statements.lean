import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ppKAtEveryPrime {X : CtxAtEveryPrime p} : KapAtEveryPrime X := fun M0 _ M => 9 * M.R ^ 2 + M0.R.factorial + M.R + 9

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isHom_ab_apply₃_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (r : Fin M.h) : IsHom p M.V fun v => M.ab v r := by
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := (exists_pair_foxDerivationMatrix₂_atEveryPrime M)
  exact hpair.2.2.1 r

theorem apply_eq_zero_of_mem_span_weight_zero_atEveryPrime {X : CtxAtEveryPrime p} {V : Subgroup X.F} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] Ω) (h0 : ∀ φ : ContinuousPadicComplexHoms p V, (φ : V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ V 0 → 𝒴 φ = 0)
    (ψ : ContinuousPadicComplexHoms p V) (hψ : (ψ : V → ℂ_[p]) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V 0)) : 𝒴 ψ = 0 := by
  have key : ∀ g ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V 0), ∃ hh : g ∈ ContinuousPadicComplexHoms p V, 𝒴 ⟨g, hh⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨H, h1, h2, he⟩ := hg
      exact ⟨he.1, h0 ⟨g, he.1⟩ ⟨H, h1, h2, he⟩⟩
    | zero => exact ⟨(ContinuousPadicComplexHoms p V).zero_mem, 𝒴.map_zero⟩
    | add g1 g2 _ _ ih1 ih2 =>
      obtain ⟨k1, e1⟩ := ih1
      obtain ⟨k2, e2⟩ := ih2
      refine ⟨(ContinuousPadicComplexHoms p V).add_mem k1 k2, ?_⟩
      have : (⟨g1 + g2, (ContinuousPadicComplexHoms p V).add_mem k1 k2⟩ : ContinuousPadicComplexHoms p V) = ⟨g1, k1⟩ + ⟨g2, k2⟩ := rfl
      rw [this, map_add, e1, e2, add_zero]
    | smul c g _ ih =>
      obtain ⟨k, e⟩ := ih
      refine ⟨(ContinuousPadicComplexHoms p V).smul_mem c k, ?_⟩
      have : (⟨c • g, (ContinuousPadicComplexHoms p V).smul_mem c k⟩ : ContinuousPadicComplexHoms p V) = c • ⟨g, k⟩ := rfl
      rw [this, map_smul, e, smul_zero]
  obtain ⟨hh, e⟩ := key _ hψ
  exact e

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Pp

end
