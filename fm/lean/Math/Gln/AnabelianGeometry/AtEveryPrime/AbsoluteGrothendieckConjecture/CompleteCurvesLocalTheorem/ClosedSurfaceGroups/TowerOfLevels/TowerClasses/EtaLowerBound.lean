import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.EtaLowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.EtaLowerBound
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem eval_eq_ap_of_sub_mem_span_weight_zero_atEveryPrime {M : L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {y : Fin (M.d + 1) → Ω}
    {𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω} (h : IsEvAtEveryPrime z y 𝒴) (φ : ContinuousPadicComplexHoms p M.V) (la : Fin (M.d + 1) → ℂ_[p])
    (hφ : (fun v : M.V => (φ : M.V → ℂ_[p]) v - ∑ j, la j * form (z.c j) (M.ab v)) ∈
      Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) : 𝒴 φ = ap p la y := by
  have hsub : ∀ k, Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V k) ≤ ContinuousPadicComplexHoms p M.V := fun k =>
    Submodule.span_le.2 fun φ ⟨_, _, _, h⟩ => h.1
  have z0 : ∀ ψ (hψ : ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)), 𝒴 ⟨ψ, hsub 0 hψ⟩ = 0 := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => exact h.1 _ hψ
    | zero => exact map_zero 𝒴
    | add f g hf hg a b => exact (map_add 𝒴 ⟨f, hsub 0 hf⟩ ⟨g, hsub 0 hg⟩).trans (by rw [a, b, add_zero])
    | smul s f hf a => exact (map_smul 𝒴 s ⟨f, hsub 0 hf⟩).trans (by rw [a, smul_zero])
  let f : Fin (M.d + 1) → ContinuousPadicComplexHoms p M.V := fun j =>
    ⟨fun v => form (z.c j) (M.ab v), hsub 1 (Submodule.subset_span (z.c_wt j))⟩
  have e : φ = ⟨_, hsub 0 hφ⟩ + ∑ j, la j • f j := Subtype.ext (funext fun v => by simp [f])
  conv_lhs => rw [e, map_add, z0 _ hφ, zero_add, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h.2 j (f j) fun _ => rfl, Algebra.smul_def]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.EtaLowerBound

end
