import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem openInertiaAction_mul_apply {h : ℕ} (act : OpenInertiaAction p h) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G)
    (x : padicRationalSpace p h) : OpenInertiaAction.fn act (σ * τ) x = OpenInertiaAction.fn act σ (OpenInertiaAction.fn act τ x) := by
  unfold OpenInertiaAction.fn
  rw [dif_pos (act.G.mul_mem hσ hτ), dif_pos hσ, dif_pos hτ,
    show (⟨σ * τ, act.G.mul_mem hσ hτ⟩ : act.G) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ from rfl, map_mul]
  rfl

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem openActionMatrix_mul (hP : Pair p ρ V act ab) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G) :
    openActionMatrix act (σ * τ) = openActionMatrix act τ * openActionMatrix act σ := by
  ext i j
  apply Subtype.ext
  rw [openActionMatrix_apply, coe_openActionMatrixEntry_of_pair hP (act.G.mul_mem hσ hτ), openInertiaAction_mul_apply act hσ hτ, linearEquiv_apply_eq_sum_single₃ (h := h),
    Matrix.mul_apply]
  change _ = (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (∑ k, openActionMatrix act τ i k * openActionMatrix act σ k j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, openActionMatrix_apply, openActionMatrix_apply]
  change _ = ((openActionMatrixEntry p act τ i k : ℤ_[p]) : ℚ_[p]) * ((openActionMatrixEntry p act σ k j : ℤ_[p]) : ℚ_[p])
  rw [coe_openActionMatrixEntry_of_pair hP hτ, coe_openActionMatrixEntry_of_pair hP hσ]

theorem openActionSubst_mul_apply (hP : Pair p ρ V act ab) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G)
    (f : padicIntMvPowerSeries p h) : openActionSubst p act (σ * τ) f = openActionSubst p act σ (openActionSubst p act τ f) := by
  rw [openActionSubst_eq_galoisSubst, openActionSubst_eq_galoisSubst, openActionSubst_eq_galoisSubst]
  exact galoisSubst_mul (openActionMatrix act) (openActionMatrix_mul hP hσ hτ) f

theorem pi_single_one_apply_ite (i j : Fin h) :
    (Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p]) j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
